/* =====================================================================
   PIXLECT Remap Auth — js/login.js (Build)
   Adapted from PIXELTube's login.js.
   Changes from PIXELTube:
   - postMessage sign-ins are accepted only from the PIXLECT account
     origin (or this page's own origin), so another site or frame
     cannot inject a fake user.
   - The user object is never posted to '*'.
   - A saved user is validated with normalizeUser before use.
   - Signing out clears the user badge.
   ===================================================================== */
(function () {
  'use strict';

  const CONFIG = {
    appName: 'Build',
    accountOrigins: ['https://www.account.pixlect-studios.com', 'https://account.pixlect-studios.com'],
    authServerDomain: 'https://www.account.pixlect-studios.com/domain.json',
    loginUrl: 'https://www.account.pixlect-studios.com/index.html',
    localDomainJson: '/domain.json',
    storageKey: 'build:pixlect_user',
    authSuccessKey: 'pixlect_auth_success',
    popupWidth: 520,
    popupHeight: 640,
    discoveryTimeoutMs: 5000
  };

  const isLocalhost = location.hostname === 'localhost' || location.hostname === '127.0.0.1';
  let currentUser = null;
  const listeners = new Set();
  let isAuthorized = false;
  let discoveryAttempted = false;
  let authPopup = null;
  let popupChecker = null;

  function fetchWithTimeout(url, options = {}) {
    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), CONFIG.discoveryTimeoutMs);
    return fetch(url, { ...options, signal: controller.signal })
      .finally(() => clearTimeout(timer));
  }

  function originAllowed(data) {
    return Array.isArray(data && data.allowedOrigins)
      ? data.allowedOrigins.includes(location.origin)
      : true;
  }

  async function checkAuthorization() {
    discoveryAttempted = true;
    try {
      const res = await fetchWithTimeout(CONFIG.authServerDomain, { cache: 'no-store', mode: 'cors', credentials: 'omit' });
      if (res.ok) { isAuthorized = originAllowed(await res.json()); return; }
    } catch (err) {
      console.warn('[pixlect] auth discovery unavailable:', err.message || err.name);
    }
    if (isLocalhost) {
      try {
        const res = await fetchWithTimeout(CONFIG.localDomainJson, { cache: 'no-store' });
        if (res.ok) { isAuthorized = originAllowed(await res.json()); return; }
      } catch (err) {
        console.warn('[pixlect] local domain discovery failed:', err.message || err.name);
      }
    }
    isAuthorized = false;
  }

  function setButtonState(state, reason) {
    const btn = document.getElementById('pixlect-login');
    if (!btn) return;
    const off = state === 'disabled';
    btn.disabled = off;
    if (off) btn.setAttribute('aria-disabled', 'true'); else btn.removeAttribute('aria-disabled');
    btn.title = off ? (reason || 'Sign-in unavailable') : 'Sign in with PIXLECT';
    btn.style.opacity = off ? '0.5' : '';
    btn.style.cursor = off ? 'not-allowed' : '';
  }

  function normalizeUser(user) {
    if (!user || typeof user !== 'object') return null;
    const username = String(user.username || user.name || '').trim().slice(0, 40);
    const uid = String(user.uid || user.id || '').trim().slice(0, 128);
    if (!username || !uid) return null;
    return { username, uid };
  }

  function finishPopup() {
    if (authPopup && !authPopup.closed) authPopup.close();
    if (popupChecker) { clearInterval(popupChecker); popupChecker = null; }
  }

  // Same-origin hand-off (only works when the login page shares this origin, e.g. localhost).
  function checkLocalStorageForAuth() {
    let authData = null;
    try { authData = localStorage.getItem(CONFIG.authSuccessKey); } catch (_) { return false; }
    if (!authData) return false;
    try {
      localStorage.removeItem(CONFIG.authSuccessKey);
      const clean = normalizeUser(JSON.parse(authData));
      if (clean) { setUser(clean); finishPopup(); return true; }
    } catch (err) {
      console.warn('[pixlect] could not read auth success payload:', err);
    }
    return false;
  }

  window.addEventListener('storage', (e) => {
    if (e.key === CONFIG.authSuccessKey) checkLocalStorageForAuth();
  });
  window.addEventListener('focus', () => {
    if (authPopup && !authPopup.closed) checkLocalStorageForAuth();
  });

  // Cross-origin hand-off from the PIXLECT account popup.
  window.addEventListener('message', (e) => {
    if (!CONFIG.accountOrigins.includes(e.origin) && e.origin !== location.origin) return;
    const d = e.data;
    if (!d || (d.type !== 'PIXLECT_AUTH_SUCCESS' && d.type !== 'PIXLECT_AUTH')) return;
    const clean = normalizeUser(d.user);
    if (!clean) return;
    setUser(clean);
    finishPopup();
  });

  function openLogin() {
    if (!isAuthorized) {
      alert('Build sign-in is not configured for this site yet.');
      return;
    }
    const popupUrl = `${CONFIG.loginUrl}?app=${encodeURIComponent(CONFIG.appName)}&mode=popup&origin=${encodeURIComponent(location.origin)}`;
    const w = CONFIG.popupWidth, h = CONFIG.popupHeight;
    const left = Math.max(0, window.screenX + (window.outerWidth - w) / 2);
    const top = Math.max(0, window.screenY + (window.outerHeight - h) / 2);
    authPopup = window.open(popupUrl, 'PixlectLogin',
      `width=${w},height=${h},left=${left},top=${top},menubar=no,toolbar=no,location=no,status=no,resizable=yes,scrollbars=yes`);
    if (!authPopup) { alert('Allow pop-ups for this site to sign in with PIXLECT.'); return; }
    if (popupChecker) clearInterval(popupChecker);
    popupChecker = setInterval(() => {
      checkLocalStorageForAuth();
      if (!authPopup || authPopup.closed) { clearInterval(popupChecker); popupChecker = null; }
    }, 500);
  }

  function setUser(user) {
    currentUser = user || null;
    try {
      if (currentUser) localStorage.setItem(CONFIG.storageKey, JSON.stringify(currentUser));
      else localStorage.removeItem(CONFIG.storageKey);
    } catch (_) {}
    renderUser();
    listeners.forEach((fn) => { try { fn(currentUser); } catch (_) {} });
  }

  function logout() { setUser(null); }

  function renderUser() {
    const btn = document.getElementById('pixlect-login');
    const slot = document.getElementById('authSlot');
    if (!currentUser) {
      if (btn) btn.hidden = false;
      if (slot) slot.textContent = '';
      return;
    }
    if (btn) btn.hidden = true;
    if (!slot) return;
    slot.textContent = '';
    const badge = document.createElement('div');
    badge.className = 'pixlect-user-badge';
    const av = document.createElement('div');
    av.className = 'pixlect-avatar';
    av.textContent = currentUser.username[0].toUpperCase();
    const txt = document.createElement('div');
    txt.className = 'pixlect-names';
    const name = document.createElement('strong');
    name.textContent = currentUser.username;
    const sub = document.createElement('small');
    sub.textContent = 'PIXLECT account';
    txt.append(name, sub);
    const out = document.createElement('button');
    out.type = 'button';
    out.className = 'sbtn ghost';
    out.textContent = 'Sign out';
    out.onclick = logout;
    badge.append(av, txt, out);
    slot.append(badge);
  }

  function bindButton() {
    const btn = document.getElementById('pixlect-login');
    if (!btn || btn.__pixlectBound) return;
    btn.__pixlectBound = true;
    btn.addEventListener('click', openLogin);
  }

  async function init() {
    bindButton();
    let saved = null;
    try { saved = localStorage.getItem(CONFIG.storageKey); } catch (_) {}
    if (saved) {
      try { setUser(normalizeUser(JSON.parse(saved))); } catch (_) { setUser(null); }
    } else renderUser();
    checkLocalStorageForAuth();
    setButtonState('disabled', 'Checking sign-in…');
    await checkAuthorization();
    setButtonState(isAuthorized ? 'enabled' : 'disabled',
      isAuthorized ? null : 'Sign-in unavailable (this site is not on the PIXLECT allowed list)');
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();

  window.PixlectAuth = {
    get user() { return currentUser; },
    get authorized() { return isAuthorized; },
    get discoveryAttempted() { return discoveryAttempted; },
    login: openLogin,
    logout,
    onChange(fn) {
      listeners.add(fn);
      if (currentUser) fn(currentUser);
      return () => listeners.delete(fn);
    }
  };
})();
