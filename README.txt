🥥𝕩
https://github.com/oneman/coconutxtreme
https://x.com/rawdod

rawdod homepage: open index.html (links to every game below)
Coconut Xtreme: open coconut.html in a browser
Frontline Rush: open flr.html in a browser
Frontline Rush 3D: open flr3d.html in a browser (software-rendered 3D, C switches 1st/3rd person)
Frontline Rush Next: open flr3d_next.html in a browser (offshoot of the 3D one on voxel mud terrain, vehicles bounce on sprung wheels)
Badaboom: open badaboom.html in a browser (Steppe Run: on-foot drone dodger, software-rendered 3D with 5 renderer styles; 5 = LUSH: flat-shaded polygons, water, dense scenery)
Badaboom (native): badaboom.c is a C port of badaboom.html for Linux (libxcb window, PipeWire sound), plus a native-only 6th renderer, RAYTRACE: a multithreaded hybrid path tracer over the LUSH world (BVH sun shadows + bounce light, raytraced water reflections, temporal accumulation); build: cc -O2 -o badaboom badaboom.c $(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lm -lpthread
Badaboom (native) Ceres escape: when a drone gets you, badaboom.c switches to a lava-tube race out of Ceres (66 s before the core blows; A/D steer, W/S climb, Shift/Space boost); escaping adds a score bonus. Native only for now.
Badaboom (native) Peace mode: press P in a run and the drones fly home; a dozen overgrown dachas appear with fruit trees, berry bushes, vegetable beds, bees, hens, cats, crane wells, samovars and off-duty soldiers gardening. F/click picks, waters, talks and sits; R eats from the basket; gardeners trade honey for what they ask for. P again goes back to war; Esc pauses. Native only for now.
Badaboom (native) Peace animals: herds roam the fields in Peace mode: mammoths (F to ride, W/S/A/D to steer), cows (milk), sheep (shear), llamas (may spit), emus (feed them a sunflower and they follow you), dogs (pet one and it follows you), cats and flocks of songbirds that scatter when you get close.
Solar System (native): solarsystem.c is an offshoot of badaboom.c stripped to its engine (rasterizer, tracer loop, xcb window, HUD font) showing the Sun, Mercury, Venus, Earth, Moon, Mars, Ceres, Jupiter with Io/Europa/Ganymede/Callisto, and Saturn with its rings, all at true size and true distance. Positions start from NASA/JPL Horizons state vectors (2026-12-13) and run through a libgmp 256-bit n-body integration (J2, solar relativity; after a simulated year Earth is within 0.1 km of Horizons, Moon 3 km, Jupiter 1 km, Saturn 14 km, Io about 1,200 km). Fly (WASD/RF, mouse), jump (0-9 pick, G go), fly at exactly light speed (L then G), zoom like a telescope (Z/X), warp time (, . / Space N); F1 POLY / F2 RAYTRACE. Build: cc -O2 -o solarsystem solarsystem.c $(pkg-config --cflags --libs xcb xcb-shm) -lgmp -lm -lpthread
