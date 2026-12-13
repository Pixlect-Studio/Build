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
- **Infinite worlds:** tick **Infinite** in Create World and new land (terrain, trees, the Rift below, villages and cities) generates at the edge as you walk, 16 blocks at a time. The world size sets how much is loaded around you. Places you changed are packed away when they slide out of view and come back as you left them; all of it saves with the world. Singleplayer only.
- **Doors, beds and furniture:** Door (two blocks tall; right click to open or close), Bed (right click: sleep through the night and respawn there), Table, Chair (turns to face you), Bookshelf and Cabinet. Village houses and city buildings come furnished.
- **Random worlds:** every new world gets a random seed (Create World → Seed; type one to share a world, or press 🎲). `/seed` shows it. Multiplayer rooms and the title screen use the classic seed 0.
- **Commands:** press `/` (or Enter, then type `/`). `/help`, `/tp x y z` (`~` = where you are; far jumps work on infinite worlds), `/time day|noon|night|midnight|0-24000`, `/give <item>`, `/fill x1 y1 z1 x2 y2 z2 <block>` (undo with Z), `/summon <mob> [count]` (`guard`, `wraith` work too), `/kill [mobs]`, `/spawnpoint`, `/fly`, `/pos`, `/seed`, `/armor off`, `/clear`. The HUD shows your world coordinates.
- **No lives:** nothing can hurt you. Rift wraiths and angry guards just shove you.
- **Swords and armour:** Stone, Iron and Diamond swords hit mobs harder (2, 3 and 4 damage). Iron, Gold and Diamond helmets, chestplates, leggings and boots: right click to wear or take off; they show on your avatar in third person.
- **Item frames and armour stands:** put a frame on a wall and right click it with any item to show it (again to take it out). Armour stands are two blocks tall: right click with armour to dress them, or with anything else to swap your armour with theirs. In multiplayer, frames, stands, the armour players wear and the swords they hold sync to everyone, including players who join later.
- **World border and the Far Lands (infinite worlds):** a shimmering border stops you 10,000 blocks out in every direction (walking, flying, driving or `/tp`). The last 400 blocks before it are the Far Lands: towering sheets of layered rock with tunnels through them.
- **Villages:** walled (low cobblestone wall with lit gates), with homes, cottages, libraries, smithies, market stalls, watchtowers and farms on big and infinite worlds; compact walled villages on 128 maps. **Cities** are bigger on big worlds (5 × 5 blocks at 256 and infinite, 7 × 7 at 384), with a fountain plaza in the middle and citizens.
- **Security villagers** arrive wherever there are at least 4 beds and 4 doors near you (villages, cities, or your own town). They guard the place, fight Rift wraiths, and chase anyone who hits a villager. **Rift wraiths** roam the Rift; swords make short work of them.
- **More structures** (Create World → Structures → More structures, on by default): desert pyramids (stepped sandstone, a treasure chamber with gold, and an old TNT trap under the floor), igloos in the snow, windmills with turning-sail crosses and hay bales, red-and-white lighthouses on the coast with a lamp room, sunken shipwrecks with treasure, ruined stone circles, and purple-roofed wizard towers full of bookshelves. They appear on island and infinite worlds; `/locate [name]` finds the nearest (also villages and cities).
- **Blueprint Tablet Mod** (Mods menu, off by default): an iPad-style tablet full of ready-made builds — cottage, watchtower, castle, pyramid, modern house, lighthouse, fountain, treehouse, bridge, rocket, giant TNT, igloo, pixel heart — plus **Random house** and **Random tower**, which come out different every time. Click with the tablet to open it, flick through the builds in a textured 3D preview (◀ ▶ or the arrow keys), turn them with ⟲ ⟳, or press 🎲 Random. **Place it** closes the tablet and shows a see-through ghost where the build will land; right click to build it. Foundations fill down to the ground on hills, rooms come out hollow, Z undoes the whole build, and in multiplayer everyone sees it.
- **Furniture Mod** (Mods menu, off by default like every mod): sofas and TVs that turn to face you, coffee tables, glowing floor lamps, potted plants, rugs, fridges, stoves and kitchen counters.
- **New blocks:** sandstone, hay bales, pumpkins, jack o’lanterns (they glow), lanterns, red and yellow flowers. Flowers and the odd pumpkin grow on grassland; village farms get hay and pumpkins.
- **My worlds:** every world saves to its own slot in the browser's cache automatically. The Singleplayer menu lists them — play, export to a `.buildworld.json` file, import a world file, or delete. The old single save moves into its own slot on first run.
- **Servers:** Multiplayer has always-on servers (Build Park, Tower Blast, Build Arena) anyone can join without a code. The first player to enter a server creates its room; joiners get the room's world size applied.
- **Resource packs:** Packs on the main menu recolours every block texture (Default, Pastel, Noir, Golden hour, Negative). The pick saves with your settings.
- **Movement:** WASD, Space to jump, double-tap Space to fly (Space up, Shift down). **Shift** on foot sneaks: slow, crouched, and you stop at block edges instead of falling off. **Ctrl** or **double-tap W** sprints (the view widens a little). You can reach blocks up to 6 away.
- **Light and sound:** the sun (or moon) casts soft shadows from blocks and trees around you, a sky/ground fill light shades everything else, and the sky fades from the fog colour at the horizon to a deeper blue overhead. Footsteps sound like what you walk on (grass, sand, wood, stone, glass).
- **Birch trees:** about a third of the trees outside the snow are birches (white bark, paler leaves). Birch logs and leaves are in the palette.
- **Cherry trees and new blocks:** rare pink cherry blossom trees grow outside the snow. New blocks: cherry log, cherry blossom, glowstone (glows), mud bricks, prismarine and moss.
- **Special TNT:** **Freeze TNT** turns everything around it to snow and ice (water freezes, magma cools to obsidian), puts out lit TNT nearby and freezes mobs for a few seconds. **Lava TNT** blasts a crater with a glowing magma floor. **Forest TNT** destroys nothing: it spreads grass and grows oak, birch and cherry trees and flowers. **Anti-gravity TNT** throws everything in its crater (and you, and mobs) high into the sky to rain back down.
- **Weather** (Settings → World → Weather): rain comes and goes, it snows in snowy places and up high, and thunderstorms darken the sky and throw lightning. Lightning sets off TNT where it strikes and knocks mobs flying. `/weather clear|rain|thunder` changes it, `/lightning` calls a strike.
- **Infinite worlds keep their explosions:** lit TNT, flying blocks, pixels and smoke move with the land when the next 16 blocks load, instead of disappearing.
- **Video settings:** Settings → Video has sun shadows (turn them off on slow computers), resolution scale, render distance, brightness, clouds, view bobbing, field of view and ray tracing. Controls has auto-jump. F1 is photo mode (hides the interface).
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
