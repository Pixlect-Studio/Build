// Build — Firebase backend: the build contest and multiplayer rooms (Firestore + anonymous Auth).
// Exposes window.BuildBackend and fires a 'buildbackend' event when it is set.
import { initializeApp } from "https://www.gstatic.com/firebasejs/13.5.0/firebase-app.js";
import { getAnalytics, isSupported } from "https://www.gstatic.com/firebasejs/13.5.0/firebase-analytics.js";
import { getAuth, signInAnonymously, onAuthStateChanged } from "https://www.gstatic.com/firebasejs/13.5.0/firebase-auth.js";
import {
  getFirestore, collection, doc, onSnapshot, setDoc, getDoc, deleteDoc, updateDoc, addDoc,
  query, where, orderBy, limit, limitToLast, serverTimestamp
} from "https://www.gstatic.com/firebasejs/13.5.0/firebase-firestore.js";

// The web config is public by design; access is controlled by firestore.rules.
const firebaseConfig = {
  apiKey: "AIzaSyDGUH1sGFidfJQSkB8Zc0eB01mGMc5_HwY",
  authDomain: "build-e019d.firebaseapp.com",
  projectId: "build-e019d",
  storageBucket: "build-e019d.firebasestorage.app",
  messagingSenderId: "843355687541",
  appId: "1:843355687541:web:498a4a5d2c0b037f3e463c",
  measurementId: "G-R2ZBWZ7L5C"
};

const app = initializeApp(firebaseConfig);
isSupported().then((ok) => { if (ok) getAnalytics(app); }).catch(() => {});
const auth = getAuth(app);
const fs = getFirestore(app);

let uid = null;
let settle;
const ready = new Promise((r) => { settle = r; });
onAuthStateChanged(auth, (u) => { if (u) { uid = u.uid; settle(uid); } });
signInAnonymously(auth).catch((e) => { console.warn('[build] Firebase sign-in failed:', e.code || e); settle(null); });

const rows = (s) => s.docs.map((d) => [d.id, d.data()]);
const ms = (v) => (v && typeof v.toMillis === 'function' ? v.toMillis() : (+v || 0));
const est = (d) => { const x = d.data({ serverTimestamps: 'estimate' }); x.at = ms(x.at); x.id = d.id; return x; };

// Multiplayer rooms:
//   rooms/{code}               name, host, hostName, pub, world, epoch, lock, at
//   rooms/{code}/players/{uid} position and held item, rewritten about 5 times a second
//   rooms/{code}/ops/{auto}    batched block changes and effects for one world epoch
//   rooms/{code}/chat/{auto}   chat lines
const roomRef = (c) => doc(fs, 'rooms', c);
const mp = {
  get uid() { return uid; },
  watchRooms(cb, err) {
    return onSnapshot(query(collection(fs, 'rooms'), orderBy('at', 'desc'), limit(40)),
      (s) => cb(s.docs.map((d) => [d.id, est(d)])), err);
  },
  async getRoom(c) { const s = await getDoc(roomRef(c)); return s.exists() ? est(s) : null; },
  createRoom(c, d) { return setDoc(roomRef(c), { ...d, at: serverTimestamp() }); },
  updateRoom(c, p) { return updateDoc(roomRef(c), { ...p, at: serverTimestamp() }); },
  watchRoom(c, cb, err) { return onSnapshot(roomRef(c), (s) => cb(s.exists() ? est(s) : null), err); },
  watchPlayers(c, cb, err) { return onSnapshot(collection(fs, 'rooms', c, 'players'), (s) => cb(rows(s)), err); },
  setPlayer(c, d) { return setDoc(doc(fs, 'rooms', c, 'players', uid), d); },
  removePlayer(c) {
    deleteDoc(doc(fs, 'rooms', c, 'skins', uid)).catch(() => {});
    return deleteDoc(doc(fs, 'rooms', c, 'players', uid));
  },
  // uploaded skin images (64 × 64 PNG data URLs), one small document per player
  watchSkins(c, cb, err) { return onSnapshot(collection(fs, 'rooms', c, 'skins'), (s) => cb(rows(s)), err); },
  setSkin(c, img) {
    const ref = doc(fs, 'rooms', c, 'skins', uid);
    return img ? setDoc(ref, { img }) : deleteDoc(ref);
  },
  watchOps(c, e, cb, err) {
    return onSnapshot(query(collection(fs, 'rooms', c, 'ops'), where('e', '==', e)),
      (s) => cb(s.docChanges().filter((x) => x.type === 'added').map((x) => est(x.doc))), err);
  },
  addOp(c, d) { return addDoc(collection(fs, 'rooms', c, 'ops'), { ...d, at: serverTimestamp() }); },
  watchChat(c, cb, err) {
    return onSnapshot(query(collection(fs, 'rooms', c, 'chat'), orderBy('at'), limitToLast(40)),
      (s) => cb(s.docs.map(est)), err);
  },
  addChat(c, d) { return addDoc(collection(fs, 'rooms', c, 'chat'), { ...d, at: serverTimestamp() }); }
};

window.BuildBackend = {
  ready,
  mp,
  get uid() { return uid; },
  async isAdmin() {
    if (!uid) return false;
    try { return (await getDoc(doc(fs, 'admins', uid))).exists(); } catch (_) { return false; }
  },
  onBuilds(cb, err) { return onSnapshot(collection(fs, 'builds'), (s) => cb(rows(s), s.metadata.fromCache), err); },
  onVotes(cb, err) { return onSnapshot(collection(fs, 'votes'), (s) => cb(rows(s)), err); },
  onTheme(cb, err) { return onSnapshot(doc(fs, 'contest', 'theme'), (s) => cb(s.exists() ? s.data().text : ''), err); },
  async submit({ title, thumb, count, rle, username, pixlectUid }) {
    await setDoc(doc(fs, 'buildData', uid), { w: 40, d: 40, h: 63, rle });
    await setDoc(doc(fs, 'builds', uid), { title, thumb, count, username, pixlectUid, at: serverTimestamp() });
  },
  setPicks(picks) { return setDoc(doc(fs, 'votes', uid), { picks }); },
  setTheme(text) { return setDoc(doc(fs, 'contest', 'theme'), { text }); },
  async remove(id) {
    await deleteDoc(doc(fs, 'builds', id));
    await deleteDoc(doc(fs, 'buildData', id));
  },
  async loadData(id) {
    const s = await getDoc(doc(fs, 'buildData', id));
    return s.exists() ? s.data() : null;
  }
};
window.dispatchEvent(new Event('buildbackend'));
