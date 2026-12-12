# Build — site setup

Build is a static site:

- `index.html`: page, menus and styles
- `js/game.js`: the game (world, 64 × 64 block textures, slabs, TNT, pixel explosions, menus, servers, multiplayer, contest UI)
- `js/backend.js`: Firebase project `build-e019d` (contest storage and multiplayer rooms)
- `js/login.js`: PIXLECT sign-in

Host the folder anywhere that serves HTTPS, for example `https://www.build.pixlect-studios.com`.
Module scripts don't run from `file://`, so test it through a local server:

```
python -m http.server 8000
```

then open http://localhost:8000 (port 8000 is already on the PIXLECT allow list).

### Trying multiplayer without Firebase

Open `http://localhost:8000/?net=local` in two tabs of the same browser. Rooms then go
through the browser's local storage instead of Firebase, so the tabs can play together.
Only use this for testing: other computers can't join.

## 1. Firebase console (project build-e019d)

1. **Authentication → Sign-in method → Anonymous → Enable.**
   Until this is on, the contest shows "offline" and multiplayer can't connect
   (the console logs `auth/configuration-not-found`).
2. **Authentication → Settings → Authorized domains:** add the domain you host Build on.
3. **Firestore Database → Create database** (production mode).
4. **Firestore → Rules:** paste `firestore.rules` and click Publish. Publish again whenever
   this file changes: the multiplayer rules are new.
5. **Make yourself an admin** (to set the theme and remove entries):
   open Build, open the contest (C), copy "Contest ID for this browser",
   then in Firestore create collection `admins` with a document whose ID is that value
   (no fields needed). Reload Build.

No Firestore indexes are needed.

## The world

- Sizes: 128, 256 or 384 blocks square (Create World, or Settings → World size), 92 blocks tall. Each size keeps its own singleplayer saves. Worlds saved before this version (128 × 64) are lifted up and get an
  Underworld dug in under them the first time you continue.
- **Create World:** Singleplayer → New island/flat world opens a Create World screen (name, world type, world size, structures). **Structures:** tick Village, City and Empire Castle — villages (island worlds) and the city stand on the surface; the Empire Castle surrounds the arrival portal in the Rift, the pale white world through the rift portal. Multiplayer worlds always get all three. Game mode: **Sandbox**; multiplayer has access of **Limited (PvP)**.
- **My worlds:** every world saves to its own slot in the browser's cache automatically. The Singleplayer menu lists them — play, export to a `.buildworld.json` file, import a world file, or delete. The old single save moves into its own slot on first run.
- **Servers:** Multiplayer has always-on servers (Build Park, Tower Blast, Build Arena) anyone can join without a code. The first player to enter a server creates its room; joiners get the room's world size applied.
- **Resource packs:** Packs on the main menu recolours every block texture (Default, Pastel, Noir, Golden hour, Negative). The pick saves with your settings.
- **Video settings:** Settings → Video has resolution scale, render distance, brightness, clouds, view bobbing, field of view and ray tracing. Controls has auto-jump. F1 is photo mode (hides the interface).
- **Mods:** every mod starts switched off. **Upload mod file (JS)** in the Mods menu runs your own `.js` mod with a `Build` object (`onTick`, `onKey`, `player`, `getBlock`/`setBlock`, `tip`, `particles`, `onDisable`, `THREE`, `scene`, `camera`). Uploaded mods stay in the list until removed.
- y 0–27 is the Underworld; rift portals connect it to the surface.
- Ray tracing (Settings, or the Y key) needs WebGL 2. If the graphics card gives up, the game
  switches it off and reloads.

## How multiplayer works

- `rooms/{code}`: the room. The creator is its host, who can lock building, hide the room
  from the public list or reset the world. The room stores its world size (128, 256 or 384);
  a player whose World size setting differs reloads into that size when joining. Every player
  generates the same world from the same seed, villages included.
- `rooms/{code}/skins/{uid}`: a player's uploaded 64 × 64 skin PNG (up to 40 KB), written once
  per change.
- `rooms/{code}/players/{uid}`: each player's position, skin, animals and cars, about 5 writes a
  second while anything moves. Each player simulates the animals they spawned; everyone else
  sees copies.
- `rooms/{code}/ops`: block changes, sent in batches every 0.2 s with the explosions and
  lit TNT that caused them. A joining player rebuilds the world from these, so a busy room
  reads more documents on join. Resetting the world starts a fresh list.
- `rooms/{code}/chat`: chat lines.

Costs grow with play time on the Firebase free tier: a player moving for an hour writes about
18,000 position documents. Old rooms are not deleted automatically; delete them in the console
(or add a scheduled clean-up) if storage grows.

## 2. PIXLECT account server

Edit `https://www.account.pixlect-studios.com/domain.json`:

- add `"Build"` to `allowedApps`
- add Build's origin(s) to `allowedOrigins`, e.g.
  `"https://build.pixlect-studios.com"` and `"https://www.build.pixlect-studios.com"`

The account login page must send the user back to the opener with
`postMessage({type:'PIXLECT_AUTH', user:{uid, username}}, origin)`, as it does for PIXELTube.
Build accepts that message only from `https://www.account.pixlect-studios.com`
or `https://account.pixlect-studios.com`.

## How identity works, and its limit

- Firestore writes are tied to an **anonymous Firebase user** per browser.
  The rules let each browser write only its own entry, votes, position and chat lines.
- The **PIXLECT username** is stored on the entry for display, and the UI requires a
  PIXLECT sign-in before submitting or voting. In multiplayer, signed-in players show their
  PIXLECT username; others show the nickname from Settings.
- The PIXLECT sign-in has no token that Firebase can check, so the rules can't verify
  it: someone who bypasses the UI could vote from several browsers, or put any name on an
  entry or in a room. To close that gap, have the PIXLECT account server mint a Firebase custom token
  (Firebase Admin SDK `createCustomToken(pixlectUid)`) and sign in with
  `signInWithCustomToken` instead of `signInAnonymously`.
