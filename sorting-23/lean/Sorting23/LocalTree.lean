import Std

namespace LocalSorting23
set_option maxHeartbeats 0
set_option maxRecDepth 16000

/-- The 20 chain labels are 0 through 19. Insert labels 20, 21, then 22. -/
def word (g : Fin 9) (u : Fin 22) (v : Fin 23) : List Nat :=
  (((List.range 20).insertIdx (6 + g.val) 20).insertIdx u.val 21).insertIdx v.val 22

inductive Plan where
  | leaf (answer : Nat)
  | ask (x y : Fin 23) (yes no : Plan)

def run (less : Fin 23 → Fin 23 → Bool) : Plan → Nat
  | .leaf id => id
  | .ask x y a b => if less x y then run less a else run less b

def height : Plan → Nat
  | .leaf _ => 0
  | .ask _ _ a b => 1 + max (height a) (height b)

def code (g : Fin 9) (u : Fin 22) (v : Fin 23) := (g.val * 22 + u.val) * 23 + v.val

/-- The outcome is a pair comparison in the actual 23-label input word. -/
def observes (w : List Nat) (x y : Fin 23) : Bool := decide (w.idxOf x.val < w.idxOf y.val)

def part0 : Plan := (.ask 12 20 (.ask 13 20 (.ask 19 22 (.ask 21 22 (.leaf 4553) (.leaf 4552)) (.leaf 4551)) (.ask 19 22 (.ask 21 22 (.leaf 4047) (.leaf 4046)) (.leaf 4045))) (.ask 19 22 (.ask 21 22 (.leaf 3541) (.leaf 3540)) (.leaf 3539)))

def part1 : Plan := (.ask 10 20 (.ask 19 22 (.ask 21 22 (.leaf 3035) (.leaf 3034)) (.leaf 3033)) (.ask 19 22 (.ask 21 22 (.leaf 2529) (.leaf 2528)) (.leaf 2527)))

def part2 : Plan := (.ask 12 20 (.ask 13 20 (.ask 19 22 (.leaf 4530) (.ask 21 22 (.leaf 4529) (.leaf 4528))) (.ask 19 22 (.leaf 4024) (.ask 21 22 (.leaf 4023) (.leaf 4022)))) (.ask 19 22 (.leaf 3518) (.ask 21 22 (.leaf 3517) (.leaf 3516))))

def part3 : Plan := (.ask 10 20 (.ask 19 22 (.leaf 3012) (.ask 21 22 (.leaf 3011) (.leaf 3010))) (.ask 19 22 (.leaf 2506) (.ask 21 22 (.leaf 2505) (.leaf 2504))))

def part4 : Plan := (.ask 12 20 (.ask 13 20 (.ask 16 22 (.ask 17 22 (.leaf 4550) (.leaf 4549)) (.leaf 4548)) (.ask 16 22 (.ask 17 22 (.leaf 4044) (.leaf 4043)) (.leaf 4042))) (.ask 16 22 (.ask 17 22 (.leaf 3538) (.leaf 3537)) (.leaf 3536)))

def part5 : Plan := (.ask 10 20 (.ask 16 22 (.ask 17 22 (.leaf 3032) (.leaf 3031)) (.leaf 3030)) (.ask 16 22 (.ask 17 22 (.leaf 2526) (.leaf 2525)) (.leaf 2524)))

def part6 : Plan := (.ask 12 20 (.ask 13 20 (.ask 16 22 (.ask 17 22 (.leaf 4527) (.leaf 4526)) (.leaf 4525)) (.ask 16 22 (.ask 17 22 (.leaf 4021) (.leaf 4020)) (.leaf 4019))) (.ask 16 22 (.ask 17 22 (.leaf 3515) (.leaf 3514)) (.leaf 3513)))

def part7 : Plan := (.ask 10 20 (.ask 16 22 (.ask 17 22 (.leaf 3009) (.leaf 3008)) (.leaf 3007)) (.ask 16 22 (.ask 17 22 (.leaf 2503) (.leaf 2502)) (.leaf 2501)))

def part8 : Plan := (.ask 18 22 (.ask 19 21 (.ask 11 20 part0 part1) (.ask 11 20 part2 part3)) (.ask 19 21 (.ask 11 20 part4 part5) (.ask 11 20 part6 part7)))

def part9 : Plan := (.ask 12 20 (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4507) (.leaf 4506)) (.leaf 4505)) (.ask 18 22 (.ask 19 22 (.leaf 4001) (.leaf 4000)) (.leaf 3999))) (.ask 18 22 (.ask 19 22 (.leaf 3495) (.leaf 3494)) (.leaf 3493)))

def part10 : Plan := (.ask 10 20 (.ask 18 22 (.ask 19 22 (.leaf 2989) (.leaf 2988)) (.leaf 2987)) (.ask 18 22 (.ask 19 22 (.leaf 2483) (.leaf 2482)) (.leaf 2481)))

def part11 : Plan := (.ask 12 20 (.ask 13 20 (.ask 16 22 (.ask 17 22 (.leaf 4504) (.leaf 4503)) (.leaf 4502)) (.ask 16 22 (.ask 17 22 (.leaf 3998) (.leaf 3997)) (.leaf 3996))) (.ask 16 22 (.ask 17 22 (.leaf 3492) (.leaf 3491)) (.leaf 3490)))

def part12 : Plan := (.ask 10 20 (.ask 16 22 (.ask 17 22 (.leaf 2986) (.leaf 2985)) (.leaf 2984)) (.ask 16 22 (.ask 17 22 (.leaf 2480) (.leaf 2479)) (.leaf 2478)))

def part13 : Plan := (.ask 12 20 (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4484) (.leaf 4483)) (.leaf 4482)) (.ask 18 22 (.ask 19 22 (.leaf 3978) (.leaf 3977)) (.leaf 3976))) (.ask 18 22 (.ask 19 22 (.leaf 3472) (.leaf 3471)) (.leaf 3470)))

def part14 : Plan := (.ask 10 20 (.ask 18 22 (.ask 19 22 (.leaf 2966) (.leaf 2965)) (.leaf 2964)) (.ask 18 22 (.ask 19 22 (.leaf 2460) (.leaf 2459)) (.leaf 2458)))

def part15 : Plan := (.ask 12 20 (.ask 13 20 (.ask 16 22 (.ask 21 22 (.leaf 4481) (.leaf 4480)) (.leaf 4479)) (.ask 16 22 (.ask 21 22 (.leaf 3975) (.leaf 3974)) (.leaf 3973))) (.ask 16 22 (.ask 21 22 (.leaf 3469) (.leaf 3468)) (.leaf 3467)))

def part16 : Plan := (.ask 10 20 (.ask 16 22 (.ask 21 22 (.leaf 2963) (.leaf 2962)) (.leaf 2961)) (.ask 16 22 (.ask 21 22 (.leaf 2457) (.leaf 2456)) (.leaf 2455)))

def part17 : Plan := (.ask 17 21 (.ask 21 22 (.ask 11 20 part9 part10) (.ask 11 20 part11 part12)) (.ask 17 22 (.ask 11 20 part13 part14) (.ask 11 20 part15 part16)))

def part18 : Plan := (.ask 12 20 (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4461) (.leaf 4460)) (.leaf 4459)) (.ask 18 22 (.ask 19 22 (.leaf 3955) (.leaf 3954)) (.leaf 3953))) (.ask 18 22 (.ask 19 22 (.leaf 3449) (.leaf 3448)) (.leaf 3447)))

def part19 : Plan := (.ask 12 20 (.ask 13 20 (.ask 16 22 (.leaf 4458) (.ask 21 22 (.leaf 4457) (.leaf 4456))) (.ask 16 22 (.leaf 3952) (.ask 21 22 (.leaf 3951) (.leaf 3950)))) (.ask 16 22 (.leaf 3446) (.ask 21 22 (.leaf 3445) (.leaf 3444))))

def part20 : Plan := (.ask 12 20 (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4438) (.leaf 4437)) (.leaf 4436)) (.ask 18 22 (.ask 19 22 (.leaf 3932) (.leaf 3931)) (.leaf 3930))) (.ask 18 22 (.ask 19 22 (.leaf 3426) (.leaf 3425)) (.leaf 3424)))

def part21 : Plan := (.ask 16 22 (.ask 12 20 (.ask 13 20 (.leaf 4435) (.leaf 3929)) (.leaf 3423)) (.ask 12 20 (.ask 13 20 (.leaf 4434) (.leaf 3928)) (.leaf 3422)))

def part22 : Plan := (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4415) (.leaf 4414)) (.leaf 4413)) (.ask 13 21 (.ask 18 22 (.ask 19 22 (.leaf 3909) (.leaf 3908)) (.leaf 3907)) (.ask 18 22 (.ask 19 22 (.leaf 3886) (.leaf 3885)) (.leaf 3884))))

def part23 : Plan := (.ask 16 22 (.ask 13 20 (.leaf 4412) (.ask 13 21 (.leaf 3906) (.leaf 3883))) (.ask 13 20 (.leaf 4411) (.ask 13 21 (.leaf 3905) (.leaf 3882))))

def part24 : Plan := (.ask 12 21 (.ask 13 21 (.ask 18 22 (.ask 19 22 (.leaf 3403) (.leaf 3402)) (.leaf 3401)) (.ask 18 22 (.ask 19 22 (.leaf 3380) (.leaf 3379)) (.leaf 3378))) (.ask 18 22 (.ask 19 22 (.leaf 3357) (.leaf 3356)) (.leaf 3355)))

def part25 : Plan := (.ask 16 22 (.ask 12 21 (.ask 13 21 (.leaf 3400) (.leaf 3377)) (.leaf 3354)) (.ask 12 21 (.ask 13 21 (.leaf 3399) (.leaf 3376)) (.leaf 3353)))

def part26 : Plan := (.ask 14 21 (.ask 15 21 (.ask 17 22 part18 part19) (.ask 17 22 part20 part21)) (.ask 12 20 (.ask 17 22 part22 part23) (.ask 17 22 part24 part25)))

def part27 : Plan := (.ask 14 21 (.ask 15 21 (.ask 18 22 (.ask 19 22 (.leaf 2943) (.leaf 2942)) (.leaf 2941)) (.ask 18 22 (.ask 19 22 (.leaf 2920) (.leaf 2919)) (.leaf 2918))) (.ask 18 22 (.ask 19 22 (.leaf 2897) (.leaf 2896)) (.leaf 2895)))

def part28 : Plan := (.ask 15 21 (.ask 16 22 (.leaf 2940) (.ask 21 22 (.leaf 2939) (.leaf 2938))) (.ask 14 21 (.ask 16 22 (.leaf 2917) (.leaf 2916)) (.ask 16 22 (.leaf 2894) (.leaf 2893))))

def part29 : Plan := (.ask 14 21 (.ask 15 21 (.ask 18 22 (.ask 19 22 (.leaf 2437) (.leaf 2436)) (.leaf 2435)) (.ask 18 22 (.ask 19 22 (.leaf 2414) (.leaf 2413)) (.leaf 2412))) (.ask 18 22 (.ask 19 22 (.leaf 2391) (.leaf 2390)) (.leaf 2389)))

def part30 : Plan := (.ask 15 21 (.ask 16 22 (.leaf 2434) (.ask 21 22 (.leaf 2433) (.leaf 2432))) (.ask 14 21 (.ask 16 22 (.leaf 2411) (.leaf 2410)) (.ask 16 22 (.leaf 2388) (.leaf 2387))))

def part31 : Plan := (.ask 11 21 (.ask 12 21 (.ask 18 22 (.ask 19 22 (.leaf 2874) (.leaf 2873)) (.leaf 2872)) (.ask 18 22 (.ask 19 22 (.leaf 2851) (.leaf 2850)) (.leaf 2849))) (.ask 18 22 (.ask 19 22 (.leaf 2828) (.leaf 2827)) (.leaf 2826)))

def part32 : Plan := (.ask 16 22 (.ask 11 21 (.ask 12 21 (.leaf 2871) (.leaf 2848)) (.leaf 2825)) (.ask 11 21 (.ask 12 21 (.leaf 2870) (.leaf 2847)) (.leaf 2824)))

def part33 : Plan := (.ask 12 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 2368) (.leaf 2367)) (.leaf 2366)) (.ask 16 22 (.leaf 2365) (.leaf 2364))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 2345) (.leaf 2344)) (.leaf 2343)) (.ask 16 22 (.leaf 2342) (.leaf 2341))))

def part34 : Plan := (.ask 10 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 2322) (.leaf 2321)) (.leaf 2320)) (.ask 16 22 (.leaf 2319) (.leaf 2318))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 2299) (.leaf 2298)) (.leaf 2297)) (.ask 16 22 (.leaf 2296) (.leaf 2295))))

def part35 : Plan := (.ask 13 21 (.ask 10 20 (.ask 17 22 part27 part28) (.ask 17 22 part29 part30)) (.ask 10 20 (.ask 17 22 part31 part32) (.ask 11 21 part33 part34)))

def part36 : Plan := (.ask 19 22 (.ask 19 21 (.ask 21 22 (.leaf 2023) (.leaf 2022)) (.ask 18 21 (.leaf 2000) (.leaf 1977))) (.ask 21 22 (.ask 18 21 (.leaf 1999) (.leaf 1976)) (.ask 19 21 (.leaf 2021) (.leaf 1998))))

def part37 : Plan := (.ask 17 22 (.ask 18 21 (.ask 19 21 (.leaf 2020) (.leaf 1997)) (.ask 21 22 (.leaf 1975) (.leaf 1974))) (.ask 16 22 (.ask 18 21 (.ask 19 21 (.leaf 2019) (.leaf 1996)) (.leaf 1973)) (.ask 18 21 (.ask 19 21 (.leaf 2018) (.leaf 1995)) (.leaf 1972))))

def part38 : Plan := (.ask 15 21 (.ask 16 21 (.ask 18 22 (.ask 19 22 (.leaf 1954) (.leaf 1953)) (.leaf 1952)) (.ask 18 22 (.ask 19 22 (.leaf 1931) (.leaf 1930)) (.leaf 1929))) (.ask 18 22 (.ask 19 22 (.leaf 1908) (.leaf 1907)) (.leaf 1906)))

def part39 : Plan := (.ask 16 22 (.ask 16 21 (.ask 21 22 (.leaf 1951) (.leaf 1950)) (.ask 15 21 (.leaf 1928) (.leaf 1905))) (.ask 21 22 (.ask 15 21 (.leaf 1927) (.leaf 1904)) (.ask 16 21 (.leaf 1949) (.leaf 1926))))

def part40 : Plan := (.ask 19 22 (.ask 19 21 (.ask 21 22 (.leaf 1517) (.leaf 1516)) (.ask 18 21 (.leaf 1494) (.leaf 1471))) (.ask 21 22 (.ask 18 21 (.leaf 1493) (.leaf 1470)) (.ask 19 21 (.leaf 1515) (.leaf 1492))))

def part41 : Plan := (.ask 17 22 (.ask 18 21 (.ask 19 21 (.leaf 1514) (.leaf 1491)) (.ask 21 22 (.leaf 1469) (.leaf 1468))) (.ask 16 22 (.ask 18 21 (.ask 19 21 (.leaf 1513) (.leaf 1490)) (.leaf 1467)) (.ask 18 21 (.ask 19 21 (.leaf 1512) (.leaf 1489)) (.leaf 1466))))

def part42 : Plan := (.ask 15 21 (.ask 16 21 (.ask 18 22 (.ask 19 22 (.leaf 1448) (.leaf 1447)) (.leaf 1446)) (.ask 18 22 (.ask 19 22 (.leaf 1425) (.leaf 1424)) (.leaf 1423))) (.ask 18 22 (.ask 19 22 (.leaf 1402) (.leaf 1401)) (.leaf 1400)))

def part43 : Plan := (.ask 16 22 (.ask 16 21 (.ask 21 22 (.leaf 1445) (.leaf 1444)) (.ask 15 21 (.leaf 1422) (.leaf 1399))) (.ask 21 22 (.ask 15 21 (.leaf 1421) (.leaf 1398)) (.ask 16 21 (.leaf 1443) (.leaf 1420))))

def part44 : Plan := (.ask 8 20 (.ask 17 21 (.ask 18 22 part36 part37) (.ask 17 22 part38 part39)) (.ask 17 21 (.ask 18 22 part40 part41) (.ask 17 22 part42 part43)))

def part45 : Plan := (.ask 19 22 (.ask 19 21 (.ask 21 22 (.leaf 1011) (.leaf 1010)) (.ask 18 21 (.leaf 988) (.leaf 965))) (.ask 21 22 (.ask 18 21 (.leaf 987) (.leaf 964)) (.ask 19 21 (.leaf 1009) (.leaf 986))))

def part46 : Plan := (.ask 17 22 (.ask 18 21 (.ask 19 21 (.leaf 1008) (.leaf 985)) (.ask 21 22 (.leaf 963) (.leaf 962))) (.ask 16 22 (.ask 18 21 (.ask 19 21 (.leaf 1007) (.leaf 984)) (.leaf 961)) (.ask 18 21 (.ask 19 21 (.leaf 1006) (.leaf 983)) (.leaf 960))))

def part47 : Plan := (.ask 15 21 (.ask 16 21 (.ask 18 22 (.ask 19 22 (.leaf 942) (.leaf 941)) (.leaf 940)) (.ask 18 22 (.ask 19 22 (.leaf 919) (.leaf 918)) (.leaf 917))) (.ask 18 22 (.ask 19 22 (.leaf 896) (.leaf 895)) (.leaf 894)))

def part48 : Plan := (.ask 16 22 (.ask 16 21 (.ask 21 22 (.leaf 939) (.leaf 938)) (.ask 15 21 (.leaf 916) (.leaf 893))) (.ask 21 22 (.ask 15 21 (.leaf 915) (.leaf 892)) (.ask 16 21 (.leaf 937) (.leaf 914))))

def part49 : Plan := (.ask 19 22 (.ask 19 21 (.ask 21 22 (.leaf 505) (.leaf 504)) (.ask 18 21 (.leaf 482) (.leaf 459))) (.ask 21 22 (.ask 18 21 (.leaf 481) (.leaf 458)) (.ask 19 21 (.leaf 503) (.leaf 480))))

def part50 : Plan := (.ask 17 22 (.ask 18 21 (.ask 19 21 (.leaf 502) (.leaf 479)) (.ask 21 22 (.leaf 457) (.leaf 456))) (.ask 16 22 (.ask 18 21 (.ask 19 21 (.leaf 501) (.leaf 478)) (.leaf 455)) (.ask 18 21 (.ask 19 21 (.leaf 500) (.leaf 477)) (.leaf 454))))

def part51 : Plan := (.ask 15 21 (.ask 16 21 (.ask 18 22 (.ask 19 22 (.leaf 436) (.leaf 435)) (.leaf 434)) (.ask 18 22 (.ask 19 22 (.leaf 413) (.leaf 412)) (.leaf 411))) (.ask 18 22 (.ask 19 22 (.leaf 390) (.leaf 389)) (.leaf 388)))

def part52 : Plan := (.ask 16 22 (.ask 16 21 (.ask 21 22 (.leaf 433) (.leaf 432)) (.ask 15 21 (.leaf 410) (.leaf 387))) (.ask 21 22 (.ask 15 21 (.leaf 409) (.leaf 386)) (.ask 16 21 (.leaf 431) (.leaf 408))))

def part53 : Plan := (.ask 6 20 (.ask 17 21 (.ask 18 22 part45 part46) (.ask 17 22 part47 part48)) (.ask 17 21 (.ask 18 22 part49 part50) (.ask 17 22 part51 part52)))

def part54 : Plan := (.ask 13 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1885) (.leaf 1884)) (.leaf 1883)) (.ask 16 22 (.leaf 1882) (.leaf 1881))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1862) (.leaf 1861)) (.leaf 1860)) (.ask 16 22 (.leaf 1859) (.leaf 1858))))

def part55 : Plan := (.ask 11 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1839) (.leaf 1838)) (.leaf 1837)) (.ask 16 22 (.leaf 1836) (.leaf 1835))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1816) (.leaf 1815)) (.leaf 1814)) (.ask 16 22 (.leaf 1813) (.leaf 1812))))

def part56 : Plan := (.ask 13 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1379) (.leaf 1378)) (.leaf 1377)) (.ask 16 22 (.leaf 1376) (.leaf 1375))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1356) (.leaf 1355)) (.leaf 1354)) (.ask 16 22 (.leaf 1353) (.leaf 1352))))

def part57 : Plan := (.ask 11 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1333) (.leaf 1332)) (.leaf 1331)) (.ask 16 22 (.leaf 1330) (.leaf 1329))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1310) (.leaf 1309)) (.leaf 1308)) (.ask 16 22 (.leaf 1307) (.leaf 1306))))

def part58 : Plan := (.ask 13 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 873) (.leaf 872)) (.leaf 871)) (.ask 16 22 (.leaf 870) (.leaf 869))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 850) (.leaf 849)) (.leaf 848)) (.ask 16 22 (.leaf 847) (.leaf 846))))

def part59 : Plan := (.ask 11 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 827) (.leaf 826)) (.leaf 825)) (.ask 16 22 (.leaf 824) (.leaf 823))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 804) (.leaf 803)) (.leaf 802)) (.ask 16 22 (.leaf 801) (.leaf 800))))

def part60 : Plan := (.ask 13 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 367) (.leaf 366)) (.leaf 365)) (.ask 16 22 (.leaf 364) (.leaf 363))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 344) (.leaf 343)) (.leaf 342)) (.ask 16 22 (.leaf 341) (.leaf 340))))

def part61 : Plan := (.ask 11 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 321) (.leaf 320)) (.leaf 319)) (.ask 16 22 (.leaf 318) (.leaf 317))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 298) (.leaf 297)) (.leaf 296)) (.ask 16 22 (.leaf 295) (.leaf 294))))

def part62 : Plan := (.ask 7 20 (.ask 8 20 (.ask 12 21 part54 part55) (.ask 12 21 part56 part57)) (.ask 6 20 (.ask 12 21 part58 part59) (.ask 12 21 part60 part61)))

def part63 : Plan := (.ask 9 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1793) (.leaf 1792)) (.leaf 1791)) (.ask 16 22 (.leaf 1790) (.leaf 1789))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1770) (.leaf 1769)) (.leaf 1768)) (.ask 16 22 (.leaf 1767) (.leaf 1766))))

def part64 : Plan := (.ask 9 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1287) (.leaf 1286)) (.leaf 1285)) (.ask 16 22 (.leaf 1284) (.leaf 1283))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 1264) (.leaf 1263)) (.leaf 1262)) (.ask 16 22 (.leaf 1261) (.leaf 1260))))

def part65 : Plan := (.ask 9 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 781) (.leaf 780)) (.leaf 779)) (.ask 16 22 (.leaf 778) (.leaf 777))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 758) (.leaf 757)) (.leaf 756)) (.ask 16 22 (.leaf 755) (.leaf 754))))

def part66 : Plan := (.ask 9 21 (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 275) (.leaf 274)) (.leaf 273)) (.ask 16 22 (.leaf 272) (.leaf 271))) (.ask 17 22 (.ask 18 22 (.ask 19 22 (.leaf 252) (.leaf 251)) (.leaf 250)) (.ask 16 22 (.leaf 249) (.leaf 248))))

def part67 : Plan := (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1241) (.leaf 1240)) (.leaf 1239)) (.ask 7 21 (.ask 18 22 (.ask 19 22 (.leaf 735) (.leaf 734)) (.leaf 733)) (.ask 18 22 (.ask 19 22 (.leaf 712) (.leaf 711)) (.leaf 710))))

def part68 : Plan := (.ask 16 22 (.ask 7 20 (.leaf 1238) (.ask 7 21 (.leaf 732) (.leaf 709))) (.ask 7 20 (.leaf 1237) (.ask 7 21 (.leaf 731) (.leaf 708))))

def part69 : Plan := (.ask 6 21 (.ask 7 21 (.ask 18 22 (.ask 19 22 (.leaf 229) (.leaf 228)) (.leaf 227)) (.ask 18 22 (.ask 19 22 (.leaf 206) (.leaf 205)) (.leaf 204))) (.ask 18 22 (.ask 19 22 (.leaf 183) (.leaf 182)) (.leaf 181)))

def part70 : Plan := (.ask 16 22 (.ask 6 21 (.ask 7 21 (.leaf 226) (.leaf 203)) (.leaf 180)) (.ask 6 21 (.ask 7 21 (.leaf 225) (.leaf 202)) (.leaf 179)))

def part71 : Plan := (.ask 8 21 (.ask 7 20 (.ask 8 20 part63 part64) (.ask 6 20 part65 part66)) (.ask 6 20 (.ask 17 22 part67 part68) (.ask 17 22 part69 part70)))

def part72 : Plan := (.ask 9 20 (.ask 16 21 (.ask 18 21 part8 part17) (.ask 11 20 part26 part35)) (.ask 14 21 (.ask 7 20 part44 part53) (.ask 10 21 part62 part71)))

def part73 : Plan := (.ask 12 20 (.ask 13 20 (.ask 14 22 (.leaf 4547) (.leaf 4546)) (.ask 13 22 (.ask 14 22 (.leaf 4041) (.leaf 4040)) (.leaf 4039))) (.ask 13 22 (.ask 14 22 (.leaf 3535) (.leaf 3534)) (.ask 12 22 (.leaf 3533) (.leaf 3532))))

def part74 : Plan := (.ask 13 20 (.ask 12 22 (.ask 13 22 (.leaf 4545) (.leaf 4544)) (.ask 11 22 (.leaf 4543) (.leaf 4542))) (.ask 11 22 (.ask 12 20 (.ask 12 22 (.leaf 4038) (.leaf 4037)) (.leaf 3531)) (.ask 12 20 (.leaf 4036) (.leaf 3530))))

def part75 : Plan := (.ask 12 20 (.ask 13 20 (.ask 14 22 (.leaf 4524) (.leaf 4523)) (.ask 13 22 (.ask 14 22 (.leaf 4018) (.leaf 4017)) (.leaf 4016))) (.ask 13 22 (.ask 14 22 (.leaf 3512) (.leaf 3511)) (.ask 12 22 (.leaf 3510) (.leaf 3509))))

def part76 : Plan := (.ask 13 20 (.ask 12 22 (.ask 13 22 (.leaf 4522) (.leaf 4521)) (.ask 11 22 (.leaf 4520) (.leaf 4519))) (.ask 11 22 (.ask 12 20 (.ask 12 22 (.leaf 4015) (.leaf 4014)) (.leaf 3508)) (.ask 12 20 (.leaf 4013) (.leaf 3507))))

def part77 : Plan := (.ask 12 20 (.ask 13 20 (.ask 14 22 (.leaf 4501) (.leaf 4500)) (.ask 13 22 (.ask 14 22 (.leaf 3995) (.leaf 3994)) (.leaf 3993))) (.ask 13 22 (.ask 14 22 (.leaf 3489) (.leaf 3488)) (.ask 12 22 (.leaf 3487) (.leaf 3486))))

def part78 : Plan := (.ask 13 20 (.ask 12 22 (.ask 13 22 (.leaf 4499) (.leaf 4498)) (.ask 11 22 (.leaf 4497) (.leaf 4496))) (.ask 11 22 (.ask 12 20 (.ask 12 22 (.leaf 3992) (.leaf 3991)) (.leaf 3485)) (.ask 12 20 (.leaf 3990) (.leaf 3484))))

def part79 : Plan := (.ask 12 20 (.ask 13 20 (.ask 14 22 (.leaf 4478) (.leaf 4477)) (.ask 13 22 (.ask 14 22 (.leaf 3972) (.leaf 3971)) (.leaf 3970))) (.ask 13 22 (.ask 14 22 (.leaf 3466) (.leaf 3465)) (.ask 12 22 (.leaf 3464) (.leaf 3463))))

def part80 : Plan := (.ask 13 20 (.ask 12 22 (.ask 13 22 (.leaf 4476) (.leaf 4475)) (.ask 11 22 (.leaf 4474) (.leaf 4473))) (.ask 11 22 (.ask 12 20 (.ask 12 22 (.leaf 3969) (.leaf 3968)) (.leaf 3462)) (.ask 12 20 (.leaf 3967) (.leaf 3461))))

def part81 : Plan := (.ask 18 21 (.ask 19 21 (.ask 20 22 part73 part74) (.ask 20 22 part75 part76)) (.ask 17 21 (.ask 20 22 part77 part78) (.ask 20 22 part79 part80)))

def part82 : Plan := (.ask 12 20 (.ask 13 20 (.ask 14 22 (.leaf 4455) (.leaf 4454)) (.ask 13 22 (.ask 14 22 (.leaf 3949) (.leaf 3948)) (.leaf 3947))) (.ask 13 22 (.ask 14 22 (.leaf 3443) (.leaf 3442)) (.ask 12 22 (.leaf 3441) (.leaf 3440))))

def part83 : Plan := (.ask 13 20 (.ask 12 22 (.ask 13 22 (.leaf 4453) (.leaf 4452)) (.ask 11 22 (.leaf 4451) (.leaf 4450))) (.ask 11 22 (.ask 12 20 (.ask 12 22 (.leaf 3946) (.leaf 3945)) (.leaf 3439)) (.ask 12 20 (.leaf 3944) (.leaf 3438))))

def part84 : Plan := (.ask 13 20 (.ask 14 22 (.ask 21 22 (.leaf 4433) (.leaf 4432)) (.ask 20 22 (.leaf 4431) (.leaf 4430))) (.ask 12 20 (.ask 14 22 (.ask 21 22 (.leaf 3927) (.leaf 3926)) (.leaf 3925)) (.ask 14 22 (.ask 21 22 (.leaf 3421) (.leaf 3420)) (.leaf 3419))))

def part85 : Plan := (.ask 12 20 (.ask 12 22 (.ask 13 20 (.leaf 4429) (.ask 20 22 (.leaf 3924) (.leaf 3923))) (.ask 11 22 (.ask 13 20 (.leaf 4428) (.leaf 3922)) (.ask 13 20 (.leaf 4427) (.leaf 3921)))) (.ask 20 22 (.ask 12 22 (.leaf 3418) (.leaf 3417)) (.ask 11 22 (.leaf 3416) (.leaf 3415))))

def part86 : Plan := (.ask 13 21 (.ask 13 20 (.ask 14 22 (.leaf 4410) (.ask 21 22 (.leaf 4409) (.leaf 4408))) (.ask 21 22 (.ask 14 22 (.leaf 3904) (.leaf 3903)) (.ask 13 22 (.leaf 3902) (.leaf 3901)))) (.ask 13 22 (.ask 14 22 (.leaf 3881) (.leaf 3880)) (.ask 21 22 (.leaf 3879) (.leaf 3878))))

def part87 : Plan := (.ask 12 22 (.ask 13 20 (.ask 13 22 (.leaf 4407) (.leaf 4406)) (.ask 13 21 (.leaf 3900) (.leaf 3877))) (.ask 11 22 (.ask 13 20 (.leaf 4405) (.ask 13 21 (.leaf 3899) (.leaf 3876))) (.ask 13 20 (.leaf 4404) (.ask 13 21 (.leaf 3898) (.leaf 3875)))))

def part88 : Plan := (.ask 13 21 (.ask 21 22 (.ask 14 22 (.leaf 3398) (.leaf 3397)) (.ask 13 22 (.leaf 3396) (.leaf 3395))) (.ask 12 21 (.ask 13 22 (.ask 14 22 (.leaf 3375) (.leaf 3374)) (.ask 21 22 (.leaf 3373) (.leaf 3372))) (.ask 13 22 (.ask 14 22 (.leaf 3352) (.leaf 3351)) (.leaf 3350))))

def part89 : Plan := (.ask 12 21 (.ask 13 21 (.ask 11 22 (.ask 20 22 (.leaf 3394) (.leaf 3393)) (.leaf 3392)) (.ask 11 22 (.ask 20 22 (.leaf 3371) (.leaf 3370)) (.leaf 3369))) (.ask 20 22 (.ask 21 22 (.leaf 3349) (.leaf 3348)) (.ask 11 22 (.leaf 3347) (.leaf 3346))))

def part90 : Plan := (.ask 14 21 (.ask 15 21 (.ask 20 22 part82 part83) (.ask 13 22 part84 part85)) (.ask 12 20 (.ask 20 22 part86 part87) (.ask 12 22 part88 part89)))

def part91 : Plan := (.ask 13 22 (.ask 14 22 (.ask 18 21 (.ask 19 21 (.leaf 3029) (.leaf 3006)) (.leaf 2983)) (.ask 18 21 (.ask 19 21 (.leaf 3028) (.leaf 3005)) (.leaf 2982))) (.ask 18 21 (.ask 19 21 (.leaf 3027) (.leaf 3004)) (.leaf 2981)))

def part92 : Plan := (.ask 16 21 (.ask 13 22 (.ask 14 22 (.leaf 2960) (.leaf 2959)) (.leaf 2958)) (.ask 13 22 (.ask 14 22 (.leaf 2937) (.leaf 2936)) (.leaf 2935)))

def part93 : Plan := (.ask 14 21 (.ask 14 22 (.ask 21 22 (.leaf 2915) (.leaf 2914)) (.ask 13 22 (.leaf 2913) (.leaf 2912))) (.ask 21 22 (.ask 14 22 (.leaf 2892) (.leaf 2891)) (.ask 13 22 (.leaf 2890) (.leaf 2889))))

def part94 : Plan := (.ask 12 21 (.ask 13 22 (.ask 14 22 (.leaf 2869) (.leaf 2868)) (.ask 21 22 (.leaf 2867) (.leaf 2866))) (.ask 11 21 (.ask 13 22 (.ask 14 22 (.leaf 2846) (.leaf 2845)) (.leaf 2844)) (.ask 13 22 (.ask 14 22 (.leaf 2823) (.leaf 2822)) (.leaf 2821))))

def part95 : Plan := (.ask 11 22 (.ask 18 21 (.ask 19 21 (.leaf 3026) (.leaf 3003)) (.leaf 2980)) (.ask 20 22 (.ask 18 21 (.ask 19 21 (.leaf 3025) (.leaf 3002)) (.leaf 2979)) (.ask 18 21 (.ask 19 21 (.leaf 3024) (.leaf 3001)) (.leaf 2978))))

def part96 : Plan := (.ask 16 21 (.ask 11 22 (.leaf 2957) (.ask 20 22 (.leaf 2956) (.leaf 2955))) (.ask 11 22 (.leaf 2934) (.ask 20 22 (.leaf 2933) (.leaf 2932))))

def part97 : Plan := (.ask 11 22 (.ask 13 21 (.ask 14 21 (.leaf 2911) (.leaf 2888)) (.leaf 2865)) (.ask 20 22 (.ask 13 21 (.ask 14 21 (.leaf 2910) (.leaf 2887)) (.leaf 2864)) (.ask 13 21 (.ask 14 21 (.leaf 2909) (.leaf 2886)) (.leaf 2863))))

def part98 : Plan := (.ask 11 21 (.ask 11 22 (.ask 21 22 (.leaf 2843) (.leaf 2842)) (.ask 20 22 (.leaf 2841) (.leaf 2840))) (.ask 21 22 (.ask 11 22 (.leaf 2820) (.leaf 2819)) (.ask 20 22 (.leaf 2818) (.leaf 2817))))

def part99 : Plan := (.ask 12 22 (.ask 15 21 (.ask 17 21 part91 part92) (.ask 13 21 part93 part94)) (.ask 15 21 (.ask 17 21 part95 part96) (.ask 12 21 part97 part98)))

def part100 : Plan := (.ask 13 22 (.ask 14 22 (.ask 18 21 (.ask 19 21 (.leaf 2523) (.leaf 2500)) (.leaf 2477)) (.ask 18 21 (.ask 19 21 (.leaf 2522) (.leaf 2499)) (.leaf 2476))) (.ask 18 21 (.ask 19 21 (.leaf 2521) (.leaf 2498)) (.leaf 2475)))

def part101 : Plan := (.ask 11 22 (.ask 18 21 (.ask 19 21 (.leaf 2520) (.leaf 2497)) (.leaf 2474)) (.ask 18 21 (.ask 19 21 (.leaf 2519) (.leaf 2496)) (.leaf 2473)))

def part102 : Plan := (.ask 14 22 (.ask 15 21 (.ask 16 21 (.leaf 2454) (.leaf 2431)) (.ask 21 22 (.leaf 2409) (.leaf 2408))) (.ask 15 21 (.ask 16 21 (.leaf 2453) (.leaf 2430)) (.leaf 2407)))

def part103 : Plan := (.ask 11 22 (.ask 12 22 (.ask 15 21 (.ask 16 21 (.leaf 2452) (.leaf 2429)) (.leaf 2406)) (.ask 15 21 (.ask 16 21 (.leaf 2451) (.leaf 2428)) (.leaf 2405))) (.ask 15 21 (.ask 16 21 (.leaf 2450) (.leaf 2427)) (.leaf 2404)))

def part104 : Plan := (.ask 13 22 (.ask 14 22 (.leaf 2386) (.ask 21 22 (.leaf 2385) (.leaf 2384))) (.ask 11 22 (.ask 12 22 (.leaf 2383) (.leaf 2382)) (.leaf 2381)))

def part105 : Plan := (.ask 21 22 (.ask 13 22 (.ask 14 22 (.leaf 2363) (.leaf 2362)) (.leaf 2361)) (.ask 11 22 (.ask 12 22 (.leaf 2360) (.leaf 2359)) (.leaf 2358)))

def part106 : Plan := (.ask 10 21 (.ask 11 21 (.ask 13 22 (.ask 14 22 (.leaf 2340) (.leaf 2339)) (.leaf 2338)) (.ask 13 22 (.ask 14 22 (.leaf 2317) (.leaf 2316)) (.leaf 2315))) (.ask 13 22 (.ask 14 22 (.leaf 2294) (.leaf 2293)) (.leaf 2292)))

def part107 : Plan := (.ask 11 22 (.ask 11 21 (.ask 21 22 (.leaf 2337) (.leaf 2336)) (.ask 10 21 (.leaf 2314) (.leaf 2291))) (.ask 21 22 (.ask 10 21 (.leaf 2313) (.leaf 2290)) (.ask 11 21 (.leaf 2335) (.leaf 2312))))

def part108 : Plan := (.ask 14 21 (.ask 17 21 (.ask 12 22 part100 part101) (.ask 13 22 part102 part103)) (.ask 12 21 (.ask 13 21 part104 part105) (.ask 12 22 part106 part107)))

def part109 : Plan := (.ask 19 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 2017) (.leaf 2016)) (.leaf 2015)) (.ask 11 22 (.leaf 2014) (.leaf 2013))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1994) (.leaf 1993)) (.leaf 1992)) (.ask 11 22 (.leaf 1991) (.leaf 1990))))

def part110 : Plan := (.ask 17 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1971) (.leaf 1970)) (.leaf 1969)) (.ask 11 22 (.leaf 1968) (.leaf 1967))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1948) (.leaf 1947)) (.leaf 1946)) (.ask 11 22 (.leaf 1945) (.leaf 1944))))

def part111 : Plan := (.ask 14 22 (.ask 21 22 (.ask 14 21 (.leaf 1903) (.leaf 1880)) (.ask 15 21 (.leaf 1925) (.leaf 1902))) (.ask 14 21 (.ask 15 21 (.leaf 1924) (.leaf 1901)) (.ask 21 22 (.leaf 1879) (.leaf 1878))))

def part112 : Plan := (.ask 11 22 (.ask 12 22 (.ask 14 21 (.ask 15 21 (.leaf 1923) (.leaf 1900)) (.leaf 1877)) (.ask 14 21 (.ask 15 21 (.leaf 1922) (.leaf 1899)) (.leaf 1876))) (.ask 14 21 (.ask 15 21 (.leaf 1921) (.leaf 1898)) (.leaf 1875)))

def part113 : Plan := (.ask 19 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1511) (.leaf 1510)) (.leaf 1509)) (.ask 11 22 (.leaf 1508) (.leaf 1507))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1488) (.leaf 1487)) (.leaf 1486)) (.ask 11 22 (.leaf 1485) (.leaf 1484))))

def part114 : Plan := (.ask 17 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1465) (.leaf 1464)) (.leaf 1463)) (.ask 11 22 (.leaf 1462) (.leaf 1461))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1442) (.leaf 1441)) (.leaf 1440)) (.ask 11 22 (.leaf 1439) (.leaf 1438))))

def part115 : Plan := (.ask 14 22 (.ask 21 22 (.ask 14 21 (.leaf 1397) (.leaf 1374)) (.ask 15 21 (.leaf 1419) (.leaf 1396))) (.ask 14 21 (.ask 15 21 (.leaf 1418) (.leaf 1395)) (.ask 21 22 (.leaf 1373) (.leaf 1372))))

def part116 : Plan := (.ask 11 22 (.ask 12 22 (.ask 14 21 (.ask 15 21 (.leaf 1417) (.leaf 1394)) (.leaf 1371)) (.ask 14 21 (.ask 15 21 (.leaf 1416) (.leaf 1393)) (.leaf 1370))) (.ask 14 21 (.ask 15 21 (.leaf 1415) (.leaf 1392)) (.leaf 1369)))

def part117 : Plan := (.ask 8 20 (.ask 16 21 (.ask 18 21 part109 part110) (.ask 13 22 part111 part112)) (.ask 16 21 (.ask 18 21 part113 part114) (.ask 13 22 part115 part116)))

def part118 : Plan := (.ask 19 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1005) (.leaf 1004)) (.leaf 1003)) (.ask 11 22 (.leaf 1002) (.leaf 1001))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 982) (.leaf 981)) (.leaf 980)) (.ask 11 22 (.leaf 979) (.leaf 978))))

def part119 : Plan := (.ask 17 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 959) (.leaf 958)) (.leaf 957)) (.ask 11 22 (.leaf 956) (.leaf 955))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 936) (.leaf 935)) (.leaf 934)) (.ask 11 22 (.leaf 933) (.leaf 932))))

def part120 : Plan := (.ask 14 22 (.ask 21 22 (.ask 14 21 (.leaf 891) (.leaf 868)) (.ask 15 21 (.leaf 913) (.leaf 890))) (.ask 14 21 (.ask 15 21 (.leaf 912) (.leaf 889)) (.ask 21 22 (.leaf 867) (.leaf 866))))

def part121 : Plan := (.ask 11 22 (.ask 12 22 (.ask 14 21 (.ask 15 21 (.leaf 911) (.leaf 888)) (.leaf 865)) (.ask 14 21 (.ask 15 21 (.leaf 910) (.leaf 887)) (.leaf 864))) (.ask 14 21 (.ask 15 21 (.leaf 909) (.leaf 886)) (.leaf 863)))

def part122 : Plan := (.ask 19 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 499) (.leaf 498)) (.leaf 497)) (.ask 11 22 (.leaf 496) (.leaf 495))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 476) (.leaf 475)) (.leaf 474)) (.ask 11 22 (.leaf 473) (.leaf 472))))

def part123 : Plan := (.ask 17 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 453) (.leaf 452)) (.leaf 451)) (.ask 11 22 (.leaf 450) (.leaf 449))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 430) (.leaf 429)) (.leaf 428)) (.ask 11 22 (.leaf 427) (.leaf 426))))

def part124 : Plan := (.ask 14 22 (.ask 21 22 (.ask 14 21 (.leaf 385) (.leaf 362)) (.ask 15 21 (.leaf 407) (.leaf 384))) (.ask 14 21 (.ask 15 21 (.leaf 406) (.leaf 383)) (.ask 21 22 (.leaf 361) (.leaf 360))))

def part125 : Plan := (.ask 11 22 (.ask 12 22 (.ask 14 21 (.ask 15 21 (.leaf 405) (.leaf 382)) (.leaf 359)) (.ask 14 21 (.ask 15 21 (.leaf 404) (.leaf 381)) (.leaf 358))) (.ask 14 21 (.ask 15 21 (.leaf 403) (.leaf 380)) (.leaf 357)))

def part126 : Plan := (.ask 6 20 (.ask 16 21 (.ask 18 21 part118 part119) (.ask 13 22 part120 part121)) (.ask 16 21 (.ask 18 21 part122 part123) (.ask 13 22 part124 part125)))

def part127 : Plan := (.ask 12 21 (.ask 13 22 (.ask 14 22 (.leaf 1857) (.leaf 1856)) (.ask 21 22 (.leaf 1855) (.leaf 1854))) (.ask 11 21 (.ask 13 22 (.ask 14 22 (.leaf 1834) (.leaf 1833)) (.leaf 1832)) (.ask 13 22 (.ask 14 22 (.leaf 1811) (.leaf 1810)) (.leaf 1809))))

def part128 : Plan := (.ask 11 22 (.ask 21 22 (.ask 11 21 (.leaf 1831) (.leaf 1808)) (.ask 12 21 (.leaf 1853) (.leaf 1830))) (.ask 11 21 (.ask 12 21 (.leaf 1852) (.leaf 1829)) (.ask 21 22 (.leaf 1807) (.leaf 1806))))

def part129 : Plan := (.ask 12 21 (.ask 13 22 (.ask 14 22 (.leaf 1351) (.leaf 1350)) (.ask 21 22 (.leaf 1349) (.leaf 1348))) (.ask 11 21 (.ask 13 22 (.ask 14 22 (.leaf 1328) (.leaf 1327)) (.leaf 1326)) (.ask 13 22 (.ask 14 22 (.leaf 1305) (.leaf 1304)) (.leaf 1303))))

def part130 : Plan := (.ask 11 22 (.ask 21 22 (.ask 11 21 (.leaf 1325) (.leaf 1302)) (.ask 12 21 (.leaf 1347) (.leaf 1324))) (.ask 11 21 (.ask 12 21 (.leaf 1346) (.leaf 1323)) (.ask 21 22 (.leaf 1301) (.leaf 1300))))

def part131 : Plan := (.ask 12 21 (.ask 13 22 (.ask 14 22 (.leaf 845) (.leaf 844)) (.ask 21 22 (.leaf 843) (.leaf 842))) (.ask 11 21 (.ask 13 22 (.ask 14 22 (.leaf 822) (.leaf 821)) (.leaf 820)) (.ask 13 22 (.ask 14 22 (.leaf 799) (.leaf 798)) (.leaf 797))))

def part132 : Plan := (.ask 11 22 (.ask 21 22 (.ask 11 21 (.leaf 819) (.leaf 796)) (.ask 12 21 (.leaf 841) (.leaf 818))) (.ask 11 21 (.ask 12 21 (.leaf 840) (.leaf 817)) (.ask 21 22 (.leaf 795) (.leaf 794))))

def part133 : Plan := (.ask 12 21 (.ask 13 22 (.ask 14 22 (.leaf 339) (.leaf 338)) (.ask 21 22 (.leaf 337) (.leaf 336))) (.ask 11 21 (.ask 13 22 (.ask 14 22 (.leaf 316) (.leaf 315)) (.leaf 314)) (.ask 13 22 (.ask 14 22 (.leaf 293) (.leaf 292)) (.leaf 291))))

def part134 : Plan := (.ask 11 22 (.ask 21 22 (.ask 11 21 (.leaf 313) (.leaf 290)) (.ask 12 21 (.leaf 335) (.leaf 312))) (.ask 11 21 (.ask 12 21 (.leaf 334) (.leaf 311)) (.ask 21 22 (.leaf 289) (.leaf 288))))

def part135 : Plan := (.ask 7 20 (.ask 8 20 (.ask 12 22 part127 part128) (.ask 12 22 part129 part130)) (.ask 6 20 (.ask 12 22 part131 part132) (.ask 12 22 part133 part134)))

def part136 : Plan := (.ask 9 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1788) (.leaf 1787)) (.leaf 1786)) (.ask 11 22 (.leaf 1785) (.leaf 1784))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1765) (.leaf 1764)) (.leaf 1763)) (.ask 11 22 (.leaf 1762) (.leaf 1761))))

def part137 : Plan := (.ask 9 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1282) (.leaf 1281)) (.leaf 1280)) (.ask 11 22 (.leaf 1279) (.leaf 1278))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 1259) (.leaf 1258)) (.leaf 1257)) (.ask 11 22 (.leaf 1256) (.leaf 1255))))

def part138 : Plan := (.ask 9 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 776) (.leaf 775)) (.leaf 774)) (.ask 11 22 (.leaf 773) (.leaf 772))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 753) (.leaf 752)) (.leaf 751)) (.ask 11 22 (.leaf 750) (.leaf 749))))

def part139 : Plan := (.ask 9 21 (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 270) (.leaf 269)) (.leaf 268)) (.ask 11 22 (.leaf 267) (.leaf 266))) (.ask 12 22 (.ask 13 22 (.ask 14 22 (.leaf 247) (.leaf 246)) (.leaf 245)) (.ask 11 22 (.leaf 244) (.leaf 243))))

def part140 : Plan := (.ask 7 20 (.ask 13 22 (.ask 14 22 (.leaf 1236) (.leaf 1235)) (.leaf 1234)) (.ask 7 21 (.ask 13 22 (.ask 14 22 (.leaf 730) (.leaf 729)) (.leaf 728)) (.ask 13 22 (.ask 14 22 (.leaf 707) (.leaf 706)) (.leaf 705))))

def part141 : Plan := (.ask 11 22 (.ask 7 20 (.leaf 1233) (.ask 7 21 (.leaf 727) (.leaf 704))) (.ask 7 20 (.leaf 1232) (.ask 7 21 (.leaf 726) (.leaf 703))))

def part142 : Plan := (.ask 6 21 (.ask 7 21 (.ask 13 22 (.ask 14 22 (.leaf 224) (.leaf 223)) (.leaf 222)) (.ask 13 22 (.ask 14 22 (.leaf 201) (.leaf 200)) (.leaf 199))) (.ask 13 22 (.ask 14 22 (.leaf 178) (.leaf 177)) (.leaf 176)))

def part143 : Plan := (.ask 11 22 (.ask 6 21 (.ask 7 21 (.leaf 221) (.leaf 198)) (.leaf 175)) (.ask 6 21 (.ask 7 21 (.leaf 220) (.leaf 197)) (.leaf 174)))

def part144 : Plan := (.ask 8 21 (.ask 7 20 (.ask 8 20 part136 part137) (.ask 6 20 part138 part139)) (.ask 6 20 (.ask 12 22 part140 part141) (.ask 12 22 part142 part143)))

def part145 : Plan := (.ask 9 20 (.ask 11 20 (.ask 16 21 part81 part90) (.ask 10 20 part99 part108)) (.ask 13 21 (.ask 7 20 part117 part126) (.ask 10 21 part135 part144)))

def part146 : Plan := (.ask 8 22 (.ask 9 22 (.ask 12 20 (.ask 13 20 (.leaf 4541) (.leaf 4035)) (.leaf 3529)) (.ask 12 20 (.ask 13 20 (.leaf 4540) (.leaf 4034)) (.leaf 3528))) (.ask 12 20 (.ask 13 20 (.leaf 4539) (.leaf 4033)) (.leaf 3527)))

def part147 : Plan := (.ask 6 22 (.ask 12 20 (.ask 13 20 (.leaf 4538) (.leaf 4032)) (.leaf 3526)) (.ask 12 20 (.ask 13 20 (.leaf 4537) (.leaf 4031)) (.leaf 3525)))

def part148 : Plan := (.ask 8 22 (.ask 9 22 (.ask 12 20 (.ask 13 20 (.leaf 4518) (.leaf 4012)) (.leaf 3506)) (.ask 12 20 (.ask 13 20 (.leaf 4517) (.leaf 4011)) (.leaf 3505))) (.ask 12 20 (.ask 13 20 (.leaf 4516) (.leaf 4010)) (.leaf 3504)))

def part149 : Plan := (.ask 6 22 (.ask 12 20 (.ask 13 20 (.leaf 4515) (.leaf 4009)) (.leaf 3503)) (.ask 12 20 (.ask 13 20 (.leaf 4514) (.leaf 4008)) (.leaf 3502)))

def part150 : Plan := (.ask 8 22 (.ask 9 22 (.ask 12 20 (.ask 13 20 (.leaf 4495) (.leaf 3989)) (.leaf 3483)) (.ask 12 20 (.ask 13 20 (.leaf 4494) (.leaf 3988)) (.leaf 3482))) (.ask 12 20 (.ask 13 20 (.leaf 4493) (.leaf 3987)) (.leaf 3481)))

def part151 : Plan := (.ask 6 22 (.ask 12 20 (.ask 13 20 (.leaf 4492) (.leaf 3986)) (.leaf 3480)) (.ask 12 20 (.ask 13 20 (.leaf 4491) (.leaf 3985)) (.leaf 3479)))

def part152 : Plan := (.ask 8 22 (.ask 9 22 (.ask 12 20 (.ask 13 20 (.leaf 4472) (.leaf 3966)) (.leaf 3460)) (.ask 12 20 (.ask 13 20 (.leaf 4471) (.leaf 3965)) (.leaf 3459))) (.ask 12 20 (.ask 13 20 (.leaf 4470) (.leaf 3964)) (.leaf 3458)))

def part153 : Plan := (.ask 6 22 (.ask 12 20 (.ask 13 20 (.leaf 4469) (.leaf 3963)) (.leaf 3457)) (.ask 12 20 (.ask 13 20 (.leaf 4468) (.leaf 3962)) (.leaf 3456)))

def part154 : Plan := (.ask 18 21 (.ask 19 21 (.ask 7 22 part146 part147) (.ask 7 22 part148 part149)) (.ask 17 21 (.ask 7 22 part150 part151) (.ask 7 22 part152 part153)))

def part155 : Plan := (.ask 8 22 (.ask 9 22 (.ask 12 20 (.ask 13 20 (.leaf 4449) (.leaf 3943)) (.leaf 3437)) (.ask 12 20 (.ask 13 20 (.leaf 4448) (.leaf 3942)) (.leaf 3436))) (.ask 12 20 (.ask 13 20 (.leaf 4447) (.leaf 3941)) (.leaf 3435)))

def part156 : Plan := (.ask 6 22 (.ask 12 20 (.ask 13 20 (.leaf 4446) (.leaf 3940)) (.leaf 3434)) (.ask 12 20 (.ask 13 20 (.leaf 4445) (.leaf 3939)) (.leaf 3433)))

def part157 : Plan := (.ask 8 22 (.ask 9 22 (.ask 12 20 (.ask 13 20 (.leaf 4426) (.leaf 3920)) (.leaf 3414)) (.ask 12 20 (.ask 13 20 (.leaf 4425) (.leaf 3919)) (.leaf 3413))) (.ask 12 20 (.ask 13 20 (.leaf 4424) (.leaf 3918)) (.leaf 3412)))

def part158 : Plan := (.ask 6 22 (.ask 12 20 (.ask 13 20 (.leaf 4423) (.leaf 3917)) (.leaf 3411)) (.ask 12 20 (.ask 13 20 (.leaf 4422) (.leaf 3916)) (.leaf 3410)))

def part159 : Plan := (.ask 8 22 (.ask 9 22 (.ask 13 20 (.leaf 4403) (.ask 13 21 (.leaf 3897) (.leaf 3874))) (.ask 13 20 (.leaf 4402) (.ask 13 21 (.leaf 3896) (.leaf 3873)))) (.ask 13 20 (.leaf 4401) (.ask 13 21 (.leaf 3895) (.leaf 3872))))

def part160 : Plan := (.ask 6 22 (.ask 13 20 (.leaf 4400) (.ask 13 21 (.leaf 3894) (.leaf 3871))) (.ask 13 20 (.leaf 4399) (.ask 13 21 (.leaf 3893) (.leaf 3870))))

def part161 : Plan := (.ask 8 22 (.ask 9 22 (.ask 12 21 (.ask 13 21 (.leaf 3391) (.leaf 3368)) (.leaf 3345)) (.ask 12 21 (.ask 13 21 (.leaf 3390) (.leaf 3367)) (.leaf 3344))) (.ask 12 21 (.ask 13 21 (.leaf 3389) (.leaf 3366)) (.leaf 3343)))

def part162 : Plan := (.ask 6 22 (.ask 12 21 (.ask 13 21 (.leaf 3388) (.leaf 3365)) (.leaf 3342)) (.ask 12 21 (.ask 13 21 (.leaf 3387) (.leaf 3364)) (.leaf 3341)))

def part163 : Plan := (.ask 14 21 (.ask 15 21 (.ask 7 22 part155 part156) (.ask 7 22 part157 part158)) (.ask 12 20 (.ask 7 22 part159 part160) (.ask 7 22 part161 part162)))

def part164 : Plan := (.ask 10 20 (.ask 18 21 (.ask 19 21 (.leaf 3023) (.leaf 3000)) (.leaf 2977)) (.ask 20 22 (.ask 18 21 (.ask 19 21 (.leaf 2518) (.leaf 2495)) (.leaf 2472)) (.ask 18 21 (.ask 19 21 (.leaf 2517) (.leaf 2494)) (.leaf 2471))))

def part165 : Plan := (.ask 16 21 (.ask 10 20 (.leaf 2954) (.ask 20 22 (.leaf 2449) (.leaf 2448))) (.ask 10 20 (.leaf 2931) (.ask 20 22 (.leaf 2426) (.leaf 2425))))

def part166 : Plan := (.ask 17 21 (.ask 18 21 (.ask 19 21 (.leaf 3022) (.leaf 2999)) (.leaf 2976)) (.ask 16 21 (.leaf 2953) (.leaf 2930)))

def part167 : Plan := (.ask 17 21 (.ask 18 21 (.ask 19 21 (.leaf 2516) (.leaf 2493)) (.leaf 2470)) (.ask 16 21 (.leaf 2447) (.leaf 2424)))

def part168 : Plan := (.ask 6 22 (.ask 7 22 (.ask 18 21 (.ask 19 21 (.leaf 3021) (.leaf 2998)) (.leaf 2975)) (.ask 18 21 (.ask 19 21 (.leaf 3020) (.leaf 2997)) (.leaf 2974))) (.ask 18 21 (.ask 19 21 (.leaf 3019) (.leaf 2996)) (.leaf 2973)))

def part169 : Plan := (.ask 16 21 (.ask 6 22 (.ask 7 22 (.leaf 2952) (.leaf 2951)) (.leaf 2950)) (.ask 6 22 (.ask 7 22 (.leaf 2929) (.leaf 2928)) (.leaf 2927)))

def part170 : Plan := (.ask 6 22 (.ask 7 22 (.ask 18 21 (.ask 19 21 (.leaf 2515) (.leaf 2492)) (.leaf 2469)) (.ask 18 21 (.ask 19 21 (.leaf 2514) (.leaf 2491)) (.leaf 2468))) (.ask 18 21 (.ask 19 21 (.leaf 2513) (.leaf 2490)) (.leaf 2467)))

def part171 : Plan := (.ask 16 21 (.ask 6 22 (.ask 7 22 (.leaf 2446) (.leaf 2445)) (.leaf 2444)) (.ask 6 22 (.ask 7 22 (.leaf 2423) (.leaf 2422)) (.leaf 2421)))

def part172 : Plan := (.ask 8 22 (.ask 9 22 (.ask 17 21 part164 part165) (.ask 10 20 part166 part167)) (.ask 10 20 (.ask 17 21 part168 part169) (.ask 17 21 part170 part171)))

def part173 : Plan := (.ask 10 20 (.ask 13 21 (.ask 14 21 (.leaf 2908) (.leaf 2885)) (.leaf 2862)) (.ask 20 22 (.ask 13 21 (.ask 14 21 (.leaf 2403) (.leaf 2380)) (.leaf 2357)) (.ask 13 21 (.ask 14 21 (.leaf 2402) (.leaf 2379)) (.leaf 2356))))

def part174 : Plan := (.ask 10 20 (.ask 13 21 (.ask 14 21 (.leaf 2907) (.leaf 2884)) (.leaf 2861)) (.ask 13 21 (.ask 14 21 (.leaf 2401) (.leaf 2378)) (.leaf 2355)))

def part175 : Plan := (.ask 20 22 (.ask 10 21 (.ask 11 21 (.leaf 2334) (.leaf 2311)) (.ask 21 22 (.leaf 2289) (.leaf 2288))) (.ask 10 20 (.ask 11 21 (.leaf 2839) (.leaf 2816)) (.ask 10 21 (.ask 11 21 (.leaf 2333) (.leaf 2310)) (.leaf 2287))))

def part176 : Plan := (.ask 10 20 (.ask 11 21 (.leaf 2838) (.leaf 2815)) (.ask 10 21 (.ask 11 21 (.leaf 2332) (.leaf 2309)) (.leaf 2286)))

def part177 : Plan := (.ask 6 22 (.ask 7 22 (.ask 13 21 (.ask 14 21 (.leaf 2906) (.leaf 2883)) (.leaf 2860)) (.ask 13 21 (.ask 14 21 (.leaf 2905) (.leaf 2882)) (.leaf 2859))) (.ask 13 21 (.ask 14 21 (.leaf 2904) (.leaf 2881)) (.leaf 2858)))

def part178 : Plan := (.ask 11 21 (.ask 6 22 (.ask 7 22 (.leaf 2837) (.leaf 2836)) (.leaf 2835)) (.ask 6 22 (.ask 7 22 (.leaf 2814) (.leaf 2813)) (.leaf 2812)))

def part179 : Plan := (.ask 6 22 (.ask 7 22 (.ask 13 21 (.ask 14 21 (.leaf 2400) (.leaf 2377)) (.leaf 2354)) (.ask 13 21 (.ask 14 21 (.leaf 2399) (.leaf 2376)) (.leaf 2353))) (.ask 13 21 (.ask 14 21 (.leaf 2398) (.leaf 2375)) (.leaf 2352)))

def part180 : Plan := (.ask 6 22 (.ask 7 22 (.ask 10 21 (.ask 11 21 (.leaf 2331) (.leaf 2308)) (.leaf 2285)) (.ask 10 21 (.ask 11 21 (.leaf 2330) (.leaf 2307)) (.leaf 2284))) (.ask 10 21 (.ask 11 21 (.leaf 2329) (.leaf 2306)) (.leaf 2283)))

def part181 : Plan := (.ask 8 22 (.ask 12 21 (.ask 9 22 part173 part174) (.ask 9 22 part175 part176)) (.ask 10 20 (.ask 12 21 part177 part178) (.ask 12 21 part179 part180)))

def part182 : Plan := (.ask 18 21 (.ask 19 21 (.ask 9 22 (.leaf 2012) (.ask 20 22 (.leaf 2011) (.leaf 2010))) (.ask 9 22 (.leaf 1989) (.ask 20 22 (.leaf 1988) (.leaf 1987)))) (.ask 17 21 (.ask 9 22 (.leaf 1966) (.ask 20 22 (.leaf 1965) (.leaf 1964))) (.ask 9 22 (.leaf 1943) (.ask 20 22 (.leaf 1942) (.leaf 1941)))))

def part183 : Plan := (.ask 9 22 (.ask 14 21 (.ask 15 21 (.leaf 1920) (.leaf 1897)) (.leaf 1874)) (.ask 20 22 (.ask 14 21 (.ask 15 21 (.leaf 1919) (.leaf 1896)) (.leaf 1873)) (.ask 14 21 (.ask 15 21 (.leaf 1918) (.leaf 1895)) (.leaf 1872))))

def part184 : Plan := (.ask 18 21 (.ask 19 21 (.ask 6 22 (.ask 7 22 (.leaf 2009) (.leaf 2008)) (.leaf 2007)) (.ask 6 22 (.ask 7 22 (.leaf 1986) (.leaf 1985)) (.leaf 1984))) (.ask 17 21 (.ask 6 22 (.ask 7 22 (.leaf 1963) (.leaf 1962)) (.leaf 1961)) (.ask 6 22 (.ask 7 22 (.leaf 1940) (.leaf 1939)) (.leaf 1938))))

def part185 : Plan := (.ask 6 22 (.ask 7 22 (.ask 14 21 (.ask 15 21 (.leaf 1917) (.leaf 1894)) (.leaf 1871)) (.ask 14 21 (.ask 15 21 (.leaf 1916) (.leaf 1893)) (.leaf 1870))) (.ask 14 21 (.ask 15 21 (.leaf 1915) (.leaf 1892)) (.leaf 1869)))

def part186 : Plan := (.ask 18 21 (.ask 19 21 (.ask 8 22 (.ask 9 22 (.leaf 1506) (.leaf 1505)) (.leaf 1504)) (.ask 8 22 (.ask 9 22 (.leaf 1483) (.leaf 1482)) (.leaf 1481))) (.ask 17 21 (.ask 8 22 (.ask 9 22 (.leaf 1460) (.leaf 1459)) (.leaf 1458)) (.ask 8 22 (.ask 9 22 (.leaf 1437) (.leaf 1436)) (.leaf 1435))))

def part187 : Plan := (.ask 8 22 (.ask 9 22 (.ask 14 21 (.ask 15 21 (.leaf 1414) (.leaf 1391)) (.leaf 1368)) (.ask 14 21 (.ask 15 21 (.leaf 1413) (.leaf 1390)) (.leaf 1367))) (.ask 14 21 (.ask 15 21 (.leaf 1412) (.leaf 1389)) (.leaf 1366)))

def part188 : Plan := (.ask 18 21 (.ask 19 21 (.ask 6 22 (.ask 7 22 (.leaf 1503) (.leaf 1502)) (.leaf 1501)) (.ask 6 22 (.ask 7 22 (.leaf 1480) (.leaf 1479)) (.leaf 1478))) (.ask 17 21 (.ask 6 22 (.ask 7 22 (.leaf 1457) (.leaf 1456)) (.leaf 1455)) (.ask 6 22 (.ask 7 22 (.leaf 1434) (.leaf 1433)) (.leaf 1432))))

def part189 : Plan := (.ask 6 22 (.ask 7 22 (.ask 14 21 (.ask 15 21 (.leaf 1411) (.leaf 1388)) (.leaf 1365)) (.ask 14 21 (.ask 15 21 (.leaf 1410) (.leaf 1387)) (.leaf 1364))) (.ask 14 21 (.ask 15 21 (.leaf 1409) (.leaf 1386)) (.leaf 1363)))

def part190 : Plan := (.ask 8 20 (.ask 8 22 (.ask 16 21 part182 part183) (.ask 16 21 part184 part185)) (.ask 20 22 (.ask 16 21 part186 part187) (.ask 16 21 part188 part189)))

def part191 : Plan := (.ask 18 21 (.ask 19 21 (.ask 8 22 (.ask 9 22 (.leaf 1000) (.leaf 999)) (.leaf 998)) (.ask 8 22 (.ask 9 22 (.leaf 977) (.leaf 976)) (.leaf 975))) (.ask 17 21 (.ask 8 22 (.ask 9 22 (.leaf 954) (.leaf 953)) (.leaf 952)) (.ask 8 22 (.ask 9 22 (.leaf 931) (.leaf 930)) (.leaf 929))))

def part192 : Plan := (.ask 8 22 (.ask 9 22 (.ask 14 21 (.ask 15 21 (.leaf 908) (.leaf 885)) (.leaf 862)) (.ask 14 21 (.ask 15 21 (.leaf 907) (.leaf 884)) (.leaf 861))) (.ask 14 21 (.ask 15 21 (.leaf 906) (.leaf 883)) (.leaf 860)))

def part193 : Plan := (.ask 18 21 (.ask 19 21 (.ask 6 22 (.ask 20 22 (.leaf 997) (.leaf 996)) (.leaf 995)) (.ask 6 22 (.ask 20 22 (.leaf 974) (.leaf 973)) (.leaf 972))) (.ask 17 21 (.ask 6 22 (.ask 20 22 (.leaf 951) (.leaf 950)) (.leaf 949)) (.ask 6 22 (.ask 20 22 (.leaf 928) (.leaf 927)) (.leaf 926))))

def part194 : Plan := (.ask 6 22 (.ask 20 22 (.ask 14 21 (.ask 15 21 (.leaf 905) (.leaf 882)) (.leaf 859)) (.ask 14 21 (.ask 15 21 (.leaf 904) (.leaf 881)) (.leaf 858))) (.ask 14 21 (.ask 15 21 (.leaf 903) (.leaf 880)) (.leaf 857)))

def part195 : Plan := (.ask 18 21 (.ask 19 21 (.ask 8 22 (.ask 9 22 (.leaf 494) (.leaf 493)) (.leaf 492)) (.ask 8 22 (.ask 9 22 (.leaf 471) (.leaf 470)) (.leaf 469))) (.ask 17 21 (.ask 8 22 (.ask 9 22 (.leaf 448) (.leaf 447)) (.leaf 446)) (.ask 8 22 (.ask 9 22 (.leaf 425) (.leaf 424)) (.leaf 423))))

def part196 : Plan := (.ask 8 22 (.ask 9 22 (.ask 14 21 (.ask 15 21 (.leaf 402) (.leaf 379)) (.leaf 356)) (.ask 14 21 (.ask 15 21 (.leaf 401) (.leaf 378)) (.leaf 355))) (.ask 14 21 (.ask 15 21 (.leaf 400) (.leaf 377)) (.leaf 354)))

def part197 : Plan := (.ask 18 21 (.ask 19 21 (.ask 6 22 (.leaf 491) (.ask 20 22 (.leaf 490) (.leaf 489))) (.ask 6 22 (.leaf 468) (.ask 20 22 (.leaf 467) (.leaf 466)))) (.ask 17 21 (.ask 6 22 (.leaf 445) (.ask 20 22 (.leaf 444) (.leaf 443))) (.ask 6 22 (.leaf 422) (.ask 20 22 (.leaf 421) (.leaf 420)))))

def part198 : Plan := (.ask 6 22 (.ask 14 21 (.ask 15 21 (.leaf 399) (.leaf 376)) (.leaf 353)) (.ask 20 22 (.ask 14 21 (.ask 15 21 (.leaf 398) (.leaf 375)) (.leaf 352)) (.ask 14 21 (.ask 15 21 (.leaf 397) (.leaf 374)) (.leaf 351))))

def part199 : Plan := (.ask 6 20 (.ask 7 22 (.ask 16 21 part191 part192) (.ask 16 21 part193 part194)) (.ask 7 22 (.ask 16 21 part195 part196) (.ask 16 21 part197 part198)))

def part200 : Plan := (.ask 9 22 (.ask 11 21 (.ask 12 21 (.leaf 1851) (.leaf 1828)) (.leaf 1805)) (.ask 20 22 (.ask 11 21 (.ask 12 21 (.leaf 1850) (.leaf 1827)) (.leaf 1804)) (.ask 11 21 (.ask 12 21 (.leaf 1849) (.leaf 1826)) (.leaf 1803))))

def part201 : Plan := (.ask 6 22 (.ask 7 22 (.ask 11 21 (.ask 12 21 (.leaf 1848) (.leaf 1825)) (.leaf 1802)) (.ask 11 21 (.ask 12 21 (.leaf 1847) (.leaf 1824)) (.leaf 1801))) (.ask 11 21 (.ask 12 21 (.leaf 1846) (.leaf 1823)) (.leaf 1800)))

def part202 : Plan := (.ask 8 22 (.ask 9 22 (.ask 11 21 (.ask 12 21 (.leaf 1345) (.leaf 1322)) (.leaf 1299)) (.ask 11 21 (.ask 12 21 (.leaf 1344) (.leaf 1321)) (.leaf 1298))) (.ask 11 21 (.ask 12 21 (.leaf 1343) (.leaf 1320)) (.leaf 1297)))

def part203 : Plan := (.ask 6 22 (.ask 7 22 (.ask 11 21 (.ask 12 21 (.leaf 1342) (.leaf 1319)) (.leaf 1296)) (.ask 11 21 (.ask 12 21 (.leaf 1341) (.leaf 1318)) (.leaf 1295))) (.ask 11 21 (.ask 12 21 (.leaf 1340) (.leaf 1317)) (.leaf 1294)))

def part204 : Plan := (.ask 8 22 (.ask 9 22 (.ask 11 21 (.ask 12 21 (.leaf 839) (.leaf 816)) (.leaf 793)) (.ask 11 21 (.ask 12 21 (.leaf 838) (.leaf 815)) (.leaf 792))) (.ask 11 21 (.ask 12 21 (.leaf 837) (.leaf 814)) (.leaf 791)))

def part205 : Plan := (.ask 6 22 (.ask 20 22 (.ask 11 21 (.ask 12 21 (.leaf 836) (.leaf 813)) (.leaf 790)) (.ask 11 21 (.ask 12 21 (.leaf 835) (.leaf 812)) (.leaf 789))) (.ask 11 21 (.ask 12 21 (.leaf 834) (.leaf 811)) (.leaf 788)))

def part206 : Plan := (.ask 8 22 (.ask 9 22 (.ask 11 21 (.ask 12 21 (.leaf 333) (.leaf 310)) (.leaf 287)) (.ask 11 21 (.ask 12 21 (.leaf 332) (.leaf 309)) (.leaf 286))) (.ask 11 21 (.ask 12 21 (.leaf 331) (.leaf 308)) (.leaf 285)))

def part207 : Plan := (.ask 6 22 (.ask 11 21 (.ask 12 21 (.leaf 330) (.leaf 307)) (.leaf 284)) (.ask 20 22 (.ask 11 21 (.ask 12 21 (.leaf 329) (.leaf 306)) (.leaf 283)) (.ask 11 21 (.ask 12 21 (.leaf 328) (.leaf 305)) (.leaf 282))))

def part208 : Plan := (.ask 7 20 (.ask 8 20 (.ask 8 22 part200 part201) (.ask 20 22 part202 part203)) (.ask 6 20 (.ask 7 22 part204 part205) (.ask 7 22 part206 part207)))

def part209 : Plan := (.ask 9 21 (.ask 8 22 (.ask 9 22 (.ask 21 22 (.leaf 1783) (.leaf 1782)) (.ask 20 22 (.leaf 1781) (.leaf 1780))) (.ask 6 22 (.ask 7 22 (.leaf 1779) (.leaf 1778)) (.leaf 1777))) (.ask 8 22 (.ask 21 22 (.ask 9 22 (.leaf 1760) (.leaf 1759)) (.ask 20 22 (.leaf 1758) (.leaf 1757))) (.ask 6 22 (.ask 7 22 (.leaf 1756) (.leaf 1755)) (.leaf 1754))))

def part210 : Plan := (.ask 9 21 (.ask 8 22 (.ask 9 22 (.ask 21 22 (.leaf 1277) (.leaf 1276)) (.leaf 1275)) (.ask 7 22 (.ask 20 22 (.leaf 1274) (.leaf 1273)) (.ask 6 22 (.leaf 1272) (.leaf 1271)))) (.ask 8 22 (.ask 9 22 (.leaf 1254) (.ask 21 22 (.leaf 1253) (.leaf 1252))) (.ask 7 22 (.ask 20 22 (.leaf 1251) (.leaf 1250)) (.ask 6 22 (.leaf 1249) (.leaf 1248)))))

def part211 : Plan := (.ask 9 21 (.ask 7 22 (.ask 9 22 (.ask 21 22 (.leaf 771) (.leaf 770)) (.ask 8 22 (.leaf 769) (.leaf 768))) (.ask 6 22 (.ask 20 22 (.leaf 767) (.leaf 766)) (.leaf 765))) (.ask 7 22 (.ask 21 22 (.ask 9 22 (.leaf 748) (.leaf 747)) (.ask 8 22 (.leaf 746) (.leaf 745))) (.ask 6 22 (.ask 20 22 (.leaf 744) (.leaf 743)) (.leaf 742))))

def part212 : Plan := (.ask 9 21 (.ask 7 22 (.ask 9 22 (.ask 21 22 (.leaf 265) (.leaf 264)) (.ask 8 22 (.leaf 263) (.leaf 262))) (.ask 6 22 (.leaf 261) (.ask 20 22 (.leaf 260) (.leaf 259)))) (.ask 7 22 (.ask 21 22 (.ask 9 22 (.leaf 242) (.leaf 241)) (.ask 8 22 (.leaf 240) (.leaf 239))) (.ask 6 22 (.leaf 238) (.ask 20 22 (.leaf 237) (.leaf 236)))))

def part213 : Plan := (.ask 7 21 (.ask 7 20 (.ask 8 22 (.ask 9 22 (.leaf 1231) (.leaf 1230)) (.leaf 1229)) (.ask 8 22 (.ask 9 22 (.leaf 725) (.leaf 724)) (.leaf 723))) (.ask 8 22 (.ask 9 22 (.leaf 702) (.leaf 701)) (.ask 7 22 (.leaf 700) (.leaf 699))))

def part214 : Plan := (.ask 7 20 (.ask 7 22 (.ask 20 22 (.leaf 1228) (.leaf 1227)) (.ask 6 22 (.leaf 1226) (.leaf 1225))) (.ask 7 21 (.ask 20 22 (.ask 7 22 (.leaf 722) (.leaf 721)) (.ask 6 22 (.leaf 720) (.leaf 719))) (.ask 6 22 (.ask 20 22 (.leaf 698) (.leaf 697)) (.leaf 696))))

def part215 : Plan := (.ask 7 21 (.ask 8 22 (.ask 9 22 (.leaf 219) (.leaf 218)) (.ask 21 22 (.leaf 217) (.leaf 216))) (.ask 6 21 (.ask 8 22 (.ask 9 22 (.leaf 196) (.leaf 195)) (.leaf 194)) (.ask 8 22 (.ask 9 22 (.leaf 173) (.leaf 172)) (.leaf 171))))

def part216 : Plan := (.ask 6 21 (.ask 6 22 (.ask 7 21 (.leaf 215) (.ask 21 22 (.leaf 193) (.leaf 192))) (.ask 7 21 (.ask 20 22 (.leaf 214) (.leaf 213)) (.ask 20 22 (.leaf 191) (.leaf 190)))) (.ask 21 22 (.ask 6 22 (.leaf 170) (.leaf 169)) (.ask 20 22 (.leaf 168) (.leaf 167))))

def part217 : Plan := (.ask 8 21 (.ask 7 20 (.ask 8 20 part209 part210) (.ask 6 20 part211 part212)) (.ask 6 20 (.ask 21 22 part213 part214) (.ask 7 22 part215 part216)))

def part218 : Plan := (.ask 9 20 (.ask 11 20 (.ask 16 21 part154 part163) (.ask 15 21 part172 part181)) (.ask 13 21 (.ask 7 20 part190 part199) (.ask 10 21 part208 part217)))

def part219 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 20 (.ask 13 20 (.leaf 4536) (.leaf 4030)) (.leaf 3524)) (.ask 12 20 (.ask 13 20 (.leaf 4535) (.leaf 4029)) (.leaf 3523))) (.ask 12 20 (.ask 13 20 (.leaf 4534) (.leaf 4028)) (.leaf 3522)))

def part220 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 20 (.ask 13 20 (.leaf 4513) (.leaf 4007)) (.leaf 3501)) (.ask 12 20 (.ask 13 20 (.leaf 4512) (.leaf 4006)) (.leaf 3500))) (.ask 12 20 (.ask 13 20 (.leaf 4511) (.leaf 4005)) (.leaf 3499)))

def part221 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 20 (.ask 13 20 (.leaf 4490) (.leaf 3984)) (.leaf 3478)) (.ask 12 20 (.ask 13 20 (.leaf 4489) (.leaf 3983)) (.leaf 3477))) (.ask 12 20 (.ask 13 20 (.leaf 4488) (.leaf 3982)) (.leaf 3476)))

def part222 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 20 (.ask 13 20 (.leaf 4467) (.leaf 3961)) (.leaf 3455)) (.ask 12 20 (.ask 13 20 (.leaf 4466) (.leaf 3960)) (.leaf 3454))) (.ask 12 20 (.ask 13 20 (.leaf 4465) (.leaf 3959)) (.leaf 3453)))

def part223 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 20 (.ask 13 20 (.leaf 4444) (.leaf 3938)) (.leaf 3432)) (.ask 12 20 (.ask 13 20 (.leaf 4443) (.leaf 3937)) (.leaf 3431))) (.ask 12 20 (.ask 13 20 (.leaf 4442) (.leaf 3936)) (.leaf 3430)))

def part224 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 20 (.ask 13 20 (.leaf 4421) (.leaf 3915)) (.leaf 3409)) (.ask 12 20 (.ask 13 20 (.leaf 4420) (.leaf 3914)) (.leaf 3408))) (.ask 12 20 (.ask 13 20 (.leaf 4419) (.leaf 3913)) (.leaf 3407)))

def part225 : Plan := (.ask 3 22 (.ask 4 22 (.ask 13 20 (.leaf 4398) (.ask 13 21 (.leaf 3892) (.leaf 3869))) (.ask 13 20 (.leaf 4397) (.ask 13 21 (.leaf 3891) (.leaf 3868)))) (.ask 13 20 (.leaf 4396) (.ask 13 21 (.leaf 3890) (.leaf 3867))))

def part226 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 21 (.ask 13 21 (.leaf 3386) (.leaf 3363)) (.leaf 3340)) (.ask 12 21 (.ask 13 21 (.leaf 3385) (.leaf 3362)) (.leaf 3339))) (.ask 12 21 (.ask 13 21 (.leaf 3384) (.leaf 3361)) (.leaf 3338)))

def part227 : Plan := (.ask 16 21 (.ask 18 21 (.ask 19 21 part219 part220) (.ask 17 21 part221 part222)) (.ask 14 21 (.ask 15 21 part223 part224) (.ask 12 20 part225 part226)))

def part228 : Plan := (.ask 3 22 (.ask 4 22 (.ask 18 21 (.ask 19 21 (.leaf 3018) (.leaf 2995)) (.leaf 2972)) (.ask 18 21 (.ask 19 21 (.leaf 3017) (.leaf 2994)) (.leaf 2971))) (.ask 18 21 (.ask 19 21 (.leaf 3016) (.leaf 2993)) (.leaf 2970)))

def part229 : Plan := (.ask 16 21 (.ask 3 22 (.ask 4 22 (.leaf 2949) (.leaf 2948)) (.leaf 2947)) (.ask 3 22 (.ask 4 22 (.leaf 2926) (.leaf 2925)) (.leaf 2924)))

def part230 : Plan := (.ask 3 22 (.ask 4 22 (.ask 13 21 (.ask 14 21 (.leaf 2903) (.leaf 2880)) (.leaf 2857)) (.ask 13 21 (.ask 14 21 (.leaf 2902) (.leaf 2879)) (.leaf 2856))) (.ask 13 21 (.ask 14 21 (.leaf 2901) (.leaf 2878)) (.leaf 2855)))

def part231 : Plan := (.ask 11 21 (.ask 3 22 (.ask 4 22 (.leaf 2834) (.leaf 2833)) (.leaf 2832)) (.ask 3 22 (.ask 4 22 (.leaf 2811) (.leaf 2810)) (.leaf 2809)))

def part232 : Plan := (.ask 3 22 (.ask 4 22 (.ask 18 21 (.ask 19 21 (.leaf 2512) (.leaf 2489)) (.leaf 2466)) (.ask 18 21 (.ask 19 21 (.leaf 2511) (.leaf 2488)) (.leaf 2465))) (.ask 18 21 (.ask 19 21 (.leaf 2510) (.leaf 2487)) (.leaf 2464)))

def part233 : Plan := (.ask 3 22 (.ask 4 22 (.ask 15 21 (.ask 16 21 (.leaf 2443) (.leaf 2420)) (.leaf 2397)) (.ask 15 21 (.ask 16 21 (.leaf 2442) (.leaf 2419)) (.leaf 2396))) (.ask 15 21 (.ask 16 21 (.leaf 2441) (.leaf 2418)) (.leaf 2395)))

def part234 : Plan := (.ask 3 22 (.ask 4 22 (.ask 12 21 (.ask 13 21 (.leaf 2374) (.leaf 2351)) (.leaf 2328)) (.ask 12 21 (.ask 13 21 (.leaf 2373) (.leaf 2350)) (.leaf 2327))) (.ask 12 21 (.ask 13 21 (.leaf 2372) (.leaf 2349)) (.leaf 2326)))

def part235 : Plan := (.ask 10 21 (.ask 3 22 (.ask 4 22 (.leaf 2305) (.leaf 2304)) (.leaf 2303)) (.ask 3 22 (.ask 4 22 (.leaf 2282) (.leaf 2281)) (.leaf 2280)))

def part236 : Plan := (.ask 10 20 (.ask 15 21 (.ask 17 21 part228 part229) (.ask 12 21 part230 part231)) (.ask 14 21 (.ask 17 21 part232 part233) (.ask 11 21 part234 part235)))

def part237 : Plan := (.ask 18 21 (.ask 19 21 (.ask 3 22 (.ask 4 22 (.leaf 2006) (.leaf 2005)) (.leaf 2004)) (.ask 3 22 (.ask 4 22 (.leaf 1983) (.leaf 1982)) (.leaf 1981))) (.ask 17 21 (.ask 3 22 (.ask 4 22 (.leaf 1960) (.leaf 1959)) (.leaf 1958)) (.ask 3 22 (.ask 4 22 (.leaf 1937) (.leaf 1936)) (.leaf 1935))))

def part238 : Plan := (.ask 3 22 (.ask 4 22 (.ask 14 21 (.ask 15 21 (.leaf 1914) (.leaf 1891)) (.leaf 1868)) (.ask 14 21 (.ask 15 21 (.leaf 1913) (.leaf 1890)) (.leaf 1867))) (.ask 14 21 (.ask 15 21 (.leaf 1912) (.leaf 1889)) (.leaf 1866)))

def part239 : Plan := (.ask 18 21 (.ask 19 21 (.ask 3 22 (.ask 4 22 (.leaf 1500) (.leaf 1499)) (.leaf 1498)) (.ask 3 22 (.ask 4 22 (.leaf 1477) (.leaf 1476)) (.leaf 1475))) (.ask 17 21 (.ask 3 22 (.ask 4 22 (.leaf 1454) (.leaf 1453)) (.leaf 1452)) (.ask 3 22 (.ask 4 22 (.leaf 1431) (.leaf 1430)) (.leaf 1429))))

def part240 : Plan := (.ask 3 22 (.ask 4 22 (.ask 14 21 (.ask 15 21 (.leaf 1408) (.leaf 1385)) (.leaf 1362)) (.ask 14 21 (.ask 15 21 (.leaf 1407) (.leaf 1384)) (.leaf 1361))) (.ask 14 21 (.ask 15 21 (.leaf 1406) (.leaf 1383)) (.leaf 1360)))

def part241 : Plan := (.ask 18 21 (.ask 19 21 (.ask 3 22 (.ask 4 22 (.leaf 994) (.leaf 993)) (.leaf 992)) (.ask 3 22 (.ask 4 22 (.leaf 971) (.leaf 970)) (.leaf 969))) (.ask 17 21 (.ask 3 22 (.ask 4 22 (.leaf 948) (.leaf 947)) (.leaf 946)) (.ask 3 22 (.ask 4 22 (.leaf 925) (.leaf 924)) (.leaf 923))))

def part242 : Plan := (.ask 3 22 (.ask 4 22 (.ask 14 21 (.ask 15 21 (.leaf 902) (.leaf 879)) (.leaf 856)) (.ask 14 21 (.ask 15 21 (.leaf 901) (.leaf 878)) (.leaf 855))) (.ask 14 21 (.ask 15 21 (.leaf 900) (.leaf 877)) (.leaf 854)))

def part243 : Plan := (.ask 18 21 (.ask 19 21 (.ask 3 22 (.ask 4 22 (.leaf 488) (.leaf 487)) (.leaf 486)) (.ask 3 22 (.ask 4 22 (.leaf 465) (.leaf 464)) (.leaf 463))) (.ask 17 21 (.ask 3 22 (.ask 4 22 (.leaf 442) (.leaf 441)) (.leaf 440)) (.ask 3 22 (.ask 4 22 (.leaf 419) (.leaf 418)) (.leaf 417))))

def part244 : Plan := (.ask 3 22 (.ask 4 22 (.ask 14 21 (.ask 15 21 (.leaf 396) (.leaf 373)) (.leaf 350)) (.ask 14 21 (.ask 15 21 (.leaf 395) (.leaf 372)) (.leaf 349))) (.ask 14 21 (.ask 15 21 (.leaf 394) (.leaf 371)) (.leaf 348)))

def part245 : Plan := (.ask 7 20 (.ask 8 20 (.ask 16 21 part237 part238) (.ask 16 21 part239 part240)) (.ask 6 20 (.ask 16 21 part241 part242) (.ask 16 21 part243 part244)))

def part246 : Plan := (.ask 3 22 (.ask 4 22 (.ask 11 21 (.ask 12 21 (.leaf 1845) (.leaf 1822)) (.leaf 1799)) (.ask 11 21 (.ask 12 21 (.leaf 1844) (.leaf 1821)) (.leaf 1798))) (.ask 11 21 (.ask 12 21 (.leaf 1843) (.leaf 1820)) (.leaf 1797)))

def part247 : Plan := (.ask 3 22 (.ask 4 22 (.ask 11 21 (.ask 12 21 (.leaf 1339) (.leaf 1316)) (.leaf 1293)) (.ask 11 21 (.ask 12 21 (.leaf 1338) (.leaf 1315)) (.leaf 1292))) (.ask 11 21 (.ask 12 21 (.leaf 1337) (.leaf 1314)) (.leaf 1291)))

def part248 : Plan := (.ask 3 22 (.ask 4 22 (.ask 11 21 (.ask 12 21 (.leaf 833) (.leaf 810)) (.leaf 787)) (.ask 11 21 (.ask 12 21 (.leaf 832) (.leaf 809)) (.leaf 786))) (.ask 11 21 (.ask 12 21 (.leaf 831) (.leaf 808)) (.leaf 785)))

def part249 : Plan := (.ask 3 22 (.ask 4 22 (.ask 11 21 (.ask 12 21 (.leaf 327) (.leaf 304)) (.leaf 281)) (.ask 11 21 (.ask 12 21 (.leaf 326) (.leaf 303)) (.leaf 280))) (.ask 11 21 (.ask 12 21 (.leaf 325) (.leaf 302)) (.leaf 279)))

def part250 : Plan := (.ask 8 20 (.ask 9 21 (.ask 3 22 (.ask 4 22 (.leaf 1776) (.leaf 1775)) (.leaf 1774)) (.ask 3 22 (.ask 4 22 (.leaf 1753) (.leaf 1752)) (.leaf 1751))) (.ask 9 21 (.ask 3 22 (.ask 4 22 (.leaf 1270) (.leaf 1269)) (.leaf 1268)) (.ask 3 22 (.ask 4 22 (.leaf 1247) (.leaf 1246)) (.leaf 1245))))

def part251 : Plan := (.ask 6 20 (.ask 9 21 (.ask 3 22 (.ask 4 22 (.leaf 764) (.leaf 763)) (.leaf 762)) (.ask 3 22 (.ask 4 22 (.leaf 741) (.leaf 740)) (.leaf 739))) (.ask 9 21 (.ask 3 22 (.ask 4 22 (.leaf 258) (.leaf 257)) (.leaf 256)) (.ask 3 22 (.ask 4 22 (.leaf 235) (.leaf 234)) (.leaf 233))))

def part252 : Plan := (.ask 3 22 (.ask 4 22 (.ask 7 20 (.leaf 1224) (.ask 7 21 (.leaf 718) (.leaf 695))) (.ask 7 20 (.leaf 1223) (.ask 7 21 (.leaf 717) (.leaf 694)))) (.ask 7 20 (.leaf 1222) (.ask 7 21 (.leaf 716) (.leaf 693))))

def part253 : Plan := (.ask 3 22 (.ask 4 22 (.ask 6 21 (.ask 7 21 (.leaf 212) (.leaf 189)) (.leaf 166)) (.ask 6 21 (.ask 7 21 (.leaf 211) (.leaf 188)) (.leaf 165))) (.ask 6 21 (.ask 7 21 (.leaf 210) (.leaf 187)) (.leaf 164)))

def part254 : Plan := (.ask 10 21 (.ask 7 20 (.ask 8 20 part246 part247) (.ask 6 20 part248 part249)) (.ask 8 21 (.ask 7 20 part250 part251) (.ask 6 20 part252 part253)))

def part255 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 20 (.ask 13 20 (.leaf 4533) (.leaf 4027)) (.leaf 3521)) (.ask 12 20 (.ask 13 20 (.leaf 4532) (.leaf 4026)) (.leaf 3520))) (.ask 12 20 (.ask 13 20 (.leaf 4531) (.leaf 4025)) (.leaf 3519)))

def part256 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 20 (.ask 13 20 (.leaf 4510) (.leaf 4004)) (.leaf 3498)) (.ask 12 20 (.ask 13 20 (.leaf 4509) (.leaf 4003)) (.leaf 3497))) (.ask 12 20 (.ask 13 20 (.leaf 4508) (.leaf 4002)) (.leaf 3496)))

def part257 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 20 (.ask 13 20 (.leaf 4487) (.leaf 3981)) (.leaf 3475)) (.ask 12 20 (.ask 13 20 (.leaf 4486) (.leaf 3980)) (.leaf 3474))) (.ask 12 20 (.ask 13 20 (.leaf 4485) (.leaf 3979)) (.leaf 3473)))

def part258 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 20 (.ask 13 20 (.leaf 4464) (.leaf 3958)) (.leaf 3452)) (.ask 12 20 (.ask 13 20 (.leaf 4463) (.leaf 3957)) (.leaf 3451))) (.ask 12 20 (.ask 13 20 (.leaf 4462) (.leaf 3956)) (.leaf 3450)))

def part259 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 20 (.ask 13 20 (.leaf 4441) (.leaf 3935)) (.leaf 3429)) (.ask 12 20 (.ask 13 20 (.leaf 4440) (.leaf 3934)) (.leaf 3428))) (.ask 12 20 (.ask 13 20 (.leaf 4439) (.leaf 3933)) (.leaf 3427)))

def part260 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 20 (.ask 13 20 (.leaf 4418) (.leaf 3912)) (.leaf 3406)) (.ask 12 20 (.ask 13 20 (.leaf 4417) (.leaf 3911)) (.leaf 3405))) (.ask 12 20 (.ask 13 20 (.leaf 4416) (.leaf 3910)) (.leaf 3404)))

def part261 : Plan := (.ask 0 22 (.ask 1 22 (.ask 13 20 (.leaf 4395) (.ask 13 21 (.leaf 3889) (.leaf 3866))) (.ask 13 20 (.leaf 4394) (.ask 13 21 (.leaf 3888) (.leaf 3865)))) (.ask 13 20 (.leaf 4393) (.ask 13 21 (.leaf 3887) (.leaf 3864))))

def part262 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 21 (.ask 13 21 (.leaf 3383) (.leaf 3360)) (.leaf 3337)) (.ask 12 21 (.ask 13 21 (.leaf 3382) (.leaf 3359)) (.leaf 3336))) (.ask 12 21 (.ask 13 21 (.leaf 3381) (.leaf 3358)) (.leaf 3335)))

def part263 : Plan := (.ask 16 21 (.ask 18 21 (.ask 19 21 part255 part256) (.ask 17 21 part257 part258)) (.ask 14 21 (.ask 15 21 part259 part260) (.ask 12 20 part261 part262)))

def part264 : Plan := (.ask 0 22 (.ask 1 22 (.ask 18 21 (.ask 19 21 (.leaf 3015) (.leaf 2992)) (.leaf 2969)) (.ask 18 21 (.ask 19 21 (.leaf 3014) (.leaf 2991)) (.leaf 2968))) (.ask 18 21 (.ask 19 21 (.leaf 3013) (.leaf 2990)) (.leaf 2967)))

def part265 : Plan := (.ask 16 21 (.ask 0 22 (.ask 1 22 (.leaf 2946) (.leaf 2945)) (.leaf 2944)) (.ask 0 22 (.ask 1 22 (.leaf 2923) (.leaf 2922)) (.leaf 2921)))

def part266 : Plan := (.ask 0 22 (.ask 1 22 (.ask 13 21 (.ask 14 21 (.leaf 2900) (.leaf 2877)) (.leaf 2854)) (.ask 13 21 (.ask 14 21 (.leaf 2899) (.leaf 2876)) (.leaf 2853))) (.ask 13 21 (.ask 14 21 (.leaf 2898) (.leaf 2875)) (.leaf 2852)))

def part267 : Plan := (.ask 11 21 (.ask 0 22 (.ask 1 22 (.leaf 2831) (.leaf 2830)) (.leaf 2829)) (.ask 0 22 (.ask 1 22 (.leaf 2808) (.leaf 2807)) (.leaf 2806)))

def part268 : Plan := (.ask 0 22 (.ask 1 22 (.ask 18 21 (.ask 19 21 (.leaf 2509) (.leaf 2486)) (.leaf 2463)) (.ask 18 21 (.ask 19 21 (.leaf 2508) (.leaf 2485)) (.leaf 2462))) (.ask 18 21 (.ask 19 21 (.leaf 2507) (.leaf 2484)) (.leaf 2461)))

def part269 : Plan := (.ask 0 22 (.ask 1 22 (.ask 15 21 (.ask 16 21 (.leaf 2440) (.leaf 2417)) (.leaf 2394)) (.ask 15 21 (.ask 16 21 (.leaf 2439) (.leaf 2416)) (.leaf 2393))) (.ask 15 21 (.ask 16 21 (.leaf 2438) (.leaf 2415)) (.leaf 2392)))

def part270 : Plan := (.ask 0 22 (.ask 1 22 (.ask 12 21 (.ask 13 21 (.leaf 2371) (.leaf 2348)) (.leaf 2325)) (.ask 12 21 (.ask 13 21 (.leaf 2370) (.leaf 2347)) (.leaf 2324))) (.ask 12 21 (.ask 13 21 (.leaf 2369) (.leaf 2346)) (.leaf 2323)))

def part271 : Plan := (.ask 10 21 (.ask 0 22 (.ask 1 22 (.leaf 2302) (.leaf 2301)) (.leaf 2300)) (.ask 0 22 (.ask 1 22 (.leaf 2279) (.leaf 2278)) (.leaf 2277)))

def part272 : Plan := (.ask 10 20 (.ask 15 21 (.ask 17 21 part264 part265) (.ask 12 21 part266 part267)) (.ask 14 21 (.ask 17 21 part268 part269) (.ask 11 21 part270 part271)))

def part273 : Plan := (.ask 18 21 (.ask 19 21 (.ask 0 22 (.ask 1 22 (.leaf 2003) (.leaf 2002)) (.leaf 2001)) (.ask 0 22 (.ask 1 22 (.leaf 1980) (.leaf 1979)) (.leaf 1978))) (.ask 17 21 (.ask 0 22 (.ask 1 22 (.leaf 1957) (.leaf 1956)) (.leaf 1955)) (.ask 0 22 (.ask 1 22 (.leaf 1934) (.leaf 1933)) (.leaf 1932))))

def part274 : Plan := (.ask 0 22 (.ask 1 22 (.ask 14 21 (.ask 15 21 (.leaf 1911) (.leaf 1888)) (.leaf 1865)) (.ask 14 21 (.ask 15 21 (.leaf 1910) (.leaf 1887)) (.leaf 1864))) (.ask 14 21 (.ask 15 21 (.leaf 1909) (.leaf 1886)) (.leaf 1863)))

def part275 : Plan := (.ask 18 21 (.ask 19 21 (.ask 0 22 (.ask 1 22 (.leaf 1497) (.leaf 1496)) (.leaf 1495)) (.ask 0 22 (.ask 1 22 (.leaf 1474) (.leaf 1473)) (.leaf 1472))) (.ask 17 21 (.ask 0 22 (.ask 1 22 (.leaf 1451) (.leaf 1450)) (.leaf 1449)) (.ask 0 22 (.ask 1 22 (.leaf 1428) (.leaf 1427)) (.leaf 1426))))

def part276 : Plan := (.ask 0 22 (.ask 1 22 (.ask 14 21 (.ask 15 21 (.leaf 1405) (.leaf 1382)) (.leaf 1359)) (.ask 14 21 (.ask 15 21 (.leaf 1404) (.leaf 1381)) (.leaf 1358))) (.ask 14 21 (.ask 15 21 (.leaf 1403) (.leaf 1380)) (.leaf 1357)))

def part277 : Plan := (.ask 18 21 (.ask 19 21 (.ask 0 22 (.ask 1 22 (.leaf 991) (.leaf 990)) (.leaf 989)) (.ask 0 22 (.ask 1 22 (.leaf 968) (.leaf 967)) (.leaf 966))) (.ask 17 21 (.ask 0 22 (.ask 1 22 (.leaf 945) (.leaf 944)) (.leaf 943)) (.ask 0 22 (.ask 1 22 (.leaf 922) (.leaf 921)) (.leaf 920))))

def part278 : Plan := (.ask 0 22 (.ask 1 22 (.ask 14 21 (.ask 15 21 (.leaf 899) (.leaf 876)) (.leaf 853)) (.ask 14 21 (.ask 15 21 (.leaf 898) (.leaf 875)) (.leaf 852))) (.ask 14 21 (.ask 15 21 (.leaf 897) (.leaf 874)) (.leaf 851)))

def part279 : Plan := (.ask 18 21 (.ask 19 21 (.ask 0 22 (.ask 1 22 (.leaf 485) (.leaf 484)) (.leaf 483)) (.ask 0 22 (.ask 1 22 (.leaf 462) (.leaf 461)) (.leaf 460))) (.ask 17 21 (.ask 0 22 (.ask 1 22 (.leaf 439) (.leaf 438)) (.leaf 437)) (.ask 0 22 (.ask 1 22 (.leaf 416) (.leaf 415)) (.leaf 414))))

def part280 : Plan := (.ask 0 22 (.ask 1 22 (.ask 14 21 (.ask 15 21 (.leaf 393) (.leaf 370)) (.leaf 347)) (.ask 14 21 (.ask 15 21 (.leaf 392) (.leaf 369)) (.leaf 346))) (.ask 14 21 (.ask 15 21 (.leaf 391) (.leaf 368)) (.leaf 345)))

def part281 : Plan := (.ask 7 20 (.ask 8 20 (.ask 16 21 part273 part274) (.ask 16 21 part275 part276)) (.ask 6 20 (.ask 16 21 part277 part278) (.ask 16 21 part279 part280)))

def part282 : Plan := (.ask 0 22 (.ask 1 22 (.ask 11 21 (.ask 12 21 (.leaf 1842) (.leaf 1819)) (.leaf 1796)) (.ask 11 21 (.ask 12 21 (.leaf 1841) (.leaf 1818)) (.leaf 1795))) (.ask 11 21 (.ask 12 21 (.leaf 1840) (.leaf 1817)) (.leaf 1794)))

def part283 : Plan := (.ask 0 22 (.ask 1 22 (.ask 11 21 (.ask 12 21 (.leaf 1336) (.leaf 1313)) (.leaf 1290)) (.ask 11 21 (.ask 12 21 (.leaf 1335) (.leaf 1312)) (.leaf 1289))) (.ask 11 21 (.ask 12 21 (.leaf 1334) (.leaf 1311)) (.leaf 1288)))

def part284 : Plan := (.ask 0 22 (.ask 1 22 (.ask 11 21 (.ask 12 21 (.leaf 830) (.leaf 807)) (.leaf 784)) (.ask 11 21 (.ask 12 21 (.leaf 829) (.leaf 806)) (.leaf 783))) (.ask 11 21 (.ask 12 21 (.leaf 828) (.leaf 805)) (.leaf 782)))

def part285 : Plan := (.ask 0 22 (.ask 1 22 (.ask 11 21 (.ask 12 21 (.leaf 324) (.leaf 301)) (.leaf 278)) (.ask 11 21 (.ask 12 21 (.leaf 323) (.leaf 300)) (.leaf 277))) (.ask 11 21 (.ask 12 21 (.leaf 322) (.leaf 299)) (.leaf 276)))

def part286 : Plan := (.ask 8 20 (.ask 9 21 (.ask 0 22 (.ask 1 22 (.leaf 1773) (.leaf 1772)) (.leaf 1771)) (.ask 0 22 (.ask 1 22 (.leaf 1750) (.leaf 1749)) (.leaf 1748))) (.ask 9 21 (.ask 0 22 (.ask 1 22 (.leaf 1267) (.leaf 1266)) (.leaf 1265)) (.ask 0 22 (.ask 1 22 (.leaf 1244) (.leaf 1243)) (.leaf 1242))))

def part287 : Plan := (.ask 6 20 (.ask 9 21 (.ask 0 22 (.ask 1 22 (.leaf 761) (.leaf 760)) (.leaf 759)) (.ask 0 22 (.ask 1 22 (.leaf 738) (.leaf 737)) (.leaf 736))) (.ask 9 21 (.ask 0 22 (.ask 1 22 (.leaf 255) (.leaf 254)) (.leaf 253)) (.ask 0 22 (.ask 1 22 (.leaf 232) (.leaf 231)) (.leaf 230))))

def part288 : Plan := (.ask 0 22 (.ask 1 22 (.ask 7 20 (.leaf 1221) (.ask 7 21 (.leaf 715) (.leaf 692))) (.ask 7 20 (.leaf 1220) (.ask 7 21 (.leaf 714) (.leaf 691)))) (.ask 7 20 (.leaf 1219) (.ask 7 21 (.leaf 713) (.leaf 690))))

def part289 : Plan := (.ask 0 22 (.ask 1 22 (.ask 6 21 (.ask 7 21 (.leaf 209) (.leaf 186)) (.leaf 163)) (.ask 6 21 (.ask 7 21 (.leaf 208) (.leaf 185)) (.leaf 162))) (.ask 6 21 (.ask 7 21 (.leaf 207) (.leaf 184)) (.leaf 161)))

def part290 : Plan := (.ask 10 21 (.ask 7 20 (.ask 8 20 part282 part283) (.ask 6 20 part284 part285)) (.ask 8 21 (.ask 7 20 part286 part287) (.ask 6 20 part288 part289)))

def part291 : Plan := (.ask 2 22 (.ask 9 20 (.ask 11 20 part227 part236) (.ask 13 21 part245 part254)) (.ask 9 20 (.ask 11 20 part263 part272) (.ask 13 21 part281 part290)))

def part292 : Plan := (.ask 13 20 (.ask 13 21 (.ask 18 22 (.ask 19 22 (.leaf 4392) (.leaf 4391)) (.leaf 4390)) (.ask 18 22 (.ask 19 22 (.leaf 4369) (.leaf 4368)) (.leaf 4367))) (.ask 18 22 (.ask 19 22 (.leaf 3863) (.leaf 3862)) (.leaf 3861)))

def part293 : Plan := (.ask 12 20 (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4346) (.leaf 4345)) (.leaf 4344)) (.ask 18 22 (.ask 19 22 (.leaf 3840) (.leaf 3839)) (.leaf 3838))) (.ask 18 22 (.ask 19 22 (.leaf 3334) (.leaf 3333)) (.leaf 3332)))

def part294 : Plan := (.ask 12 20 (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4323) (.leaf 4322)) (.leaf 4321)) (.ask 18 22 (.ask 19 22 (.leaf 3817) (.leaf 3816)) (.leaf 3815))) (.ask 11 20 (.ask 18 22 (.ask 19 22 (.leaf 3311) (.leaf 3310)) (.leaf 3309)) (.ask 18 22 (.ask 19 22 (.leaf 2805) (.leaf 2804)) (.leaf 2803))))

def part295 : Plan := (.ask 12 20 (.ask 13 20 (.ask 18 22 (.ask 19 22 (.leaf 4300) (.leaf 4299)) (.leaf 4298)) (.ask 18 22 (.ask 19 22 (.leaf 3794) (.leaf 3793)) (.leaf 3792))) (.ask 11 20 (.ask 18 22 (.ask 19 22 (.leaf 3288) (.leaf 3287)) (.leaf 3286)) (.ask 18 22 (.ask 19 22 (.leaf 2782) (.leaf 2781)) (.leaf 2780))))

def part296 : Plan := (.ask 7 21 (.ask 8 21 (.ask 18 22 (.ask 19 22 (.leaf 4277) (.leaf 4276)) (.leaf 4275)) (.ask 18 22 (.ask 19 22 (.leaf 4254) (.leaf 4253)) (.leaf 4252))) (.ask 18 22 (.ask 19 22 (.leaf 4231) (.leaf 4230)) (.leaf 4229)))

def part297 : Plan := (.ask 7 21 (.ask 8 21 (.ask 18 22 (.ask 19 22 (.leaf 3771) (.leaf 3770)) (.leaf 3769)) (.ask 18 22 (.ask 19 22 (.leaf 3748) (.leaf 3747)) (.leaf 3746))) (.ask 18 22 (.ask 19 22 (.leaf 3725) (.leaf 3724)) (.leaf 3723)))

def part298 : Plan := (.ask 7 21 (.ask 8 21 (.ask 18 22 (.ask 19 22 (.leaf 3265) (.leaf 3264)) (.leaf 3263)) (.ask 18 22 (.ask 19 22 (.leaf 3242) (.leaf 3241)) (.leaf 3240))) (.ask 18 22 (.ask 19 22 (.leaf 3219) (.leaf 3218)) (.leaf 3217)))

def part299 : Plan := (.ask 7 21 (.ask 8 21 (.ask 18 22 (.ask 19 22 (.leaf 2759) (.leaf 2758)) (.leaf 2757)) (.ask 18 22 (.ask 19 22 (.leaf 2736) (.leaf 2735)) (.leaf 2734))) (.ask 18 22 (.ask 19 22 (.leaf 2713) (.leaf 2712)) (.leaf 2711)))

def part300 : Plan := (.ask 9 21 (.ask 11 21 (.ask 12 21 part292 part293) (.ask 10 21 part294 part295)) (.ask 12 20 (.ask 13 20 part296 part297) (.ask 11 20 part298 part299)))

def part301 : Plan := (.ask 4 21 (.ask 5 21 (.ask 18 22 (.ask 19 22 (.leaf 4208) (.leaf 4207)) (.leaf 4206)) (.ask 18 22 (.ask 19 22 (.leaf 4185) (.leaf 4184)) (.leaf 4183))) (.ask 3 21 (.ask 18 22 (.ask 19 22 (.leaf 4162) (.leaf 4161)) (.leaf 4160)) (.ask 18 22 (.ask 19 22 (.leaf 4139) (.leaf 4138)) (.leaf 4137))))

def part302 : Plan := (.ask 0 21 (.ask 1 21 (.ask 18 22 (.ask 19 22 (.leaf 4116) (.leaf 4115)) (.leaf 4114)) (.ask 18 22 (.ask 19 22 (.leaf 4093) (.leaf 4092)) (.leaf 4091))) (.ask 18 22 (.ask 19 22 (.leaf 4070) (.leaf 4069)) (.leaf 4068)))

def part303 : Plan := (.ask 4 21 (.ask 5 21 (.ask 18 22 (.ask 19 22 (.leaf 3702) (.leaf 3701)) (.leaf 3700)) (.ask 18 22 (.ask 19 22 (.leaf 3679) (.leaf 3678)) (.leaf 3677))) (.ask 3 21 (.ask 18 22 (.ask 19 22 (.leaf 3656) (.leaf 3655)) (.leaf 3654)) (.ask 18 22 (.ask 19 22 (.leaf 3633) (.leaf 3632)) (.leaf 3631))))

def part304 : Plan := (.ask 0 21 (.ask 1 21 (.ask 18 22 (.ask 19 22 (.leaf 3610) (.leaf 3609)) (.leaf 3608)) (.ask 18 22 (.ask 19 22 (.leaf 3587) (.leaf 3586)) (.leaf 3585))) (.ask 18 22 (.ask 19 22 (.leaf 3564) (.leaf 3563)) (.leaf 3562)))

def part305 : Plan := (.ask 4 21 (.ask 5 21 (.ask 18 22 (.ask 19 22 (.leaf 3196) (.leaf 3195)) (.leaf 3194)) (.ask 18 22 (.ask 19 22 (.leaf 3173) (.leaf 3172)) (.leaf 3171))) (.ask 3 21 (.ask 18 22 (.ask 19 22 (.leaf 3150) (.leaf 3149)) (.leaf 3148)) (.ask 18 22 (.ask 19 22 (.leaf 3127) (.leaf 3126)) (.leaf 3125))))

def part306 : Plan := (.ask 0 21 (.ask 1 21 (.ask 18 22 (.ask 19 22 (.leaf 3104) (.leaf 3103)) (.leaf 3102)) (.ask 18 22 (.ask 19 22 (.leaf 3081) (.leaf 3080)) (.leaf 3079))) (.ask 18 22 (.ask 19 22 (.leaf 3058) (.leaf 3057)) (.leaf 3056)))

def part307 : Plan := (.ask 4 21 (.ask 5 21 (.ask 18 22 (.ask 19 22 (.leaf 2690) (.leaf 2689)) (.leaf 2688)) (.ask 18 22 (.ask 19 22 (.leaf 2667) (.leaf 2666)) (.leaf 2665))) (.ask 3 21 (.ask 18 22 (.ask 19 22 (.leaf 2644) (.leaf 2643)) (.leaf 2642)) (.ask 18 22 (.ask 19 22 (.leaf 2621) (.leaf 2620)) (.leaf 2619))))

def part308 : Plan := (.ask 0 21 (.ask 1 21 (.ask 18 22 (.ask 19 22 (.leaf 2598) (.leaf 2597)) (.leaf 2596)) (.ask 18 22 (.ask 19 22 (.leaf 2575) (.leaf 2574)) (.leaf 2573))) (.ask 18 22 (.ask 19 22 (.leaf 2552) (.leaf 2551)) (.leaf 2550)))

def part309 : Plan := (.ask 12 20 (.ask 13 20 (.ask 2 21 part301 part302) (.ask 2 21 part303 part304)) (.ask 11 20 (.ask 2 21 part305 part306) (.ask 2 21 part307 part308)))

def part310 : Plan := (.ask 9 20 (.ask 9 21 (.ask 18 22 (.ask 19 22 (.leaf 2276) (.leaf 2275)) (.leaf 2274)) (.ask 18 22 (.ask 19 22 (.leaf 2253) (.leaf 2252)) (.leaf 2251))) (.ask 18 22 (.ask 19 22 (.leaf 1747) (.leaf 1746)) (.leaf 1745)))

def part311 : Plan := (.ask 9 20 (.ask 18 22 (.ask 19 22 (.leaf 2230) (.leaf 2229)) (.leaf 2228)) (.ask 18 22 (.ask 19 22 (.leaf 1724) (.leaf 1723)) (.leaf 1722)))

def part312 : Plan := (.ask 5 21 (.ask 6 21 (.ask 18 22 (.ask 19 22 (.leaf 2207) (.leaf 2206)) (.leaf 2205)) (.ask 18 22 (.ask 19 22 (.leaf 2184) (.leaf 2183)) (.leaf 2182))) (.ask 18 22 (.ask 19 22 (.leaf 2161) (.leaf 2160)) (.leaf 2159)))

def part313 : Plan := (.ask 5 21 (.ask 6 21 (.ask 18 22 (.ask 19 22 (.leaf 1701) (.leaf 1700)) (.leaf 1699)) (.ask 18 22 (.ask 19 22 (.leaf 1678) (.leaf 1677)) (.leaf 1676))) (.ask 18 22 (.ask 19 22 (.leaf 1655) (.leaf 1654)) (.leaf 1653)))

def part314 : Plan := (.ask 2 21 (.ask 3 21 (.ask 18 22 (.ask 19 22 (.leaf 2138) (.leaf 2137)) (.leaf 2136)) (.ask 18 22 (.ask 19 22 (.leaf 2115) (.leaf 2114)) (.leaf 2113))) (.ask 18 22 (.ask 19 22 (.leaf 2092) (.leaf 2091)) (.leaf 2090)))

def part315 : Plan := (.ask 0 21 (.ask 18 22 (.ask 19 22 (.leaf 2069) (.leaf 2068)) (.leaf 2067)) (.ask 18 22 (.ask 19 22 (.leaf 2046) (.leaf 2045)) (.leaf 2044)))

def part316 : Plan := (.ask 2 21 (.ask 3 21 (.ask 18 22 (.ask 19 22 (.leaf 1632) (.leaf 1631)) (.leaf 1630)) (.ask 18 22 (.ask 19 22 (.leaf 1609) (.leaf 1608)) (.leaf 1607))) (.ask 18 22 (.ask 19 22 (.leaf 1586) (.leaf 1585)) (.leaf 1584)))

def part317 : Plan := (.ask 0 21 (.ask 18 22 (.ask 19 22 (.leaf 1563) (.leaf 1562)) (.leaf 1561)) (.ask 18 22 (.ask 19 22 (.leaf 1540) (.leaf 1539)) (.leaf 1538)))

def part318 : Plan := (.ask 4 21 (.ask 7 21 (.ask 8 21 part310 part311) (.ask 9 20 part312 part313)) (.ask 9 20 (.ask 1 21 part314 part315) (.ask 1 21 part316 part317)))

def part319 : Plan := (.ask 7 20 (.ask 7 21 (.ask 18 22 (.ask 19 22 (.leaf 1218) (.leaf 1217)) (.leaf 1216)) (.ask 18 22 (.ask 19 22 (.leaf 1195) (.leaf 1194)) (.leaf 1193))) (.ask 18 22 (.ask 19 22 (.leaf 689) (.leaf 688)) (.leaf 687)))

def part320 : Plan := (.ask 6 20 (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1172) (.leaf 1171)) (.leaf 1170)) (.ask 18 22 (.ask 19 22 (.leaf 666) (.leaf 665)) (.leaf 664))) (.ask 18 22 (.ask 19 22 (.leaf 160) (.leaf 159)) (.leaf 158)))

def part321 : Plan := (.ask 6 20 (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1149) (.leaf 1148)) (.leaf 1147)) (.ask 18 22 (.ask 19 22 (.leaf 643) (.leaf 642)) (.leaf 641))) (.ask 18 22 (.ask 19 22 (.leaf 137) (.leaf 136)) (.leaf 135)))

def part322 : Plan := (.ask 6 20 (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1126) (.leaf 1125)) (.leaf 1124)) (.ask 18 22 (.ask 19 22 (.leaf 620) (.leaf 619)) (.leaf 618))) (.ask 18 22 (.ask 19 22 (.leaf 114) (.leaf 113)) (.leaf 112)))

def part323 : Plan := (.ask 6 20 (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1103) (.leaf 1102)) (.leaf 1101)) (.ask 18 22 (.ask 19 22 (.leaf 597) (.leaf 596)) (.leaf 595))) (.ask 18 22 (.ask 19 22 (.leaf 91) (.leaf 90)) (.leaf 89)))

def part324 : Plan := (.ask 6 20 (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1080) (.leaf 1079)) (.leaf 1078)) (.ask 18 22 (.ask 19 22 (.leaf 574) (.leaf 573)) (.leaf 572))) (.ask 18 22 (.ask 19 22 (.leaf 68) (.leaf 67)) (.leaf 66)))

def part325 : Plan := (.ask 6 20 (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1057) (.leaf 1056)) (.leaf 1055)) (.ask 18 22 (.ask 19 22 (.leaf 551) (.leaf 550)) (.leaf 549))) (.ask 18 22 (.ask 19 22 (.leaf 45) (.leaf 44)) (.leaf 43)))

def part326 : Plan := (.ask 6 20 (.ask 7 20 (.ask 18 22 (.ask 19 22 (.leaf 1034) (.leaf 1033)) (.leaf 1032)) (.ask 18 22 (.ask 19 22 (.leaf 528) (.leaf 527)) (.leaf 526))) (.ask 18 22 (.ask 19 22 (.leaf 22) (.leaf 21)) (.leaf 20)))

def part327 : Plan := (.ask 3 21 (.ask 5 21 (.ask 6 21 part319 part320) (.ask 4 21 part321 part322)) (.ask 1 21 (.ask 2 21 part323 part324) (.ask 0 21 part325 part326)))

def part328 : Plan := (.ask 13 20 (.ask 13 21 (.ask 15 22 (.ask 16 22 (.leaf 4389) (.leaf 4388)) (.leaf 4387)) (.ask 15 22 (.ask 16 22 (.leaf 4366) (.leaf 4365)) (.leaf 4364))) (.ask 15 22 (.ask 16 22 (.leaf 3860) (.leaf 3859)) (.leaf 3858)))

def part329 : Plan := (.ask 12 20 (.ask 13 20 (.ask 15 22 (.ask 16 22 (.leaf 4343) (.leaf 4342)) (.leaf 4341)) (.ask 15 22 (.ask 16 22 (.leaf 3837) (.leaf 3836)) (.leaf 3835))) (.ask 15 22 (.ask 16 22 (.leaf 3331) (.leaf 3330)) (.leaf 3329)))

def part330 : Plan := (.ask 12 20 (.ask 13 20 (.ask 15 22 (.ask 16 22 (.leaf 4320) (.leaf 4319)) (.leaf 4318)) (.ask 15 22 (.ask 16 22 (.leaf 3814) (.leaf 3813)) (.leaf 3812))) (.ask 11 20 (.ask 15 22 (.ask 16 22 (.leaf 3308) (.leaf 3307)) (.leaf 3306)) (.ask 15 22 (.ask 16 22 (.leaf 2802) (.leaf 2801)) (.leaf 2800))))

def part331 : Plan := (.ask 12 20 (.ask 13 20 (.ask 15 22 (.ask 16 22 (.leaf 4297) (.leaf 4296)) (.leaf 4295)) (.ask 15 22 (.ask 16 22 (.leaf 3791) (.leaf 3790)) (.leaf 3789))) (.ask 11 20 (.ask 15 22 (.ask 16 22 (.leaf 3285) (.leaf 3284)) (.leaf 3283)) (.ask 15 22 (.ask 16 22 (.leaf 2779) (.leaf 2778)) (.leaf 2777))))

def part332 : Plan := (.ask 7 21 (.ask 8 21 (.ask 15 22 (.ask 16 22 (.leaf 4274) (.leaf 4273)) (.leaf 4272)) (.ask 15 22 (.ask 16 22 (.leaf 4251) (.leaf 4250)) (.leaf 4249))) (.ask 15 22 (.ask 16 22 (.leaf 4228) (.leaf 4227)) (.leaf 4226)))

def part333 : Plan := (.ask 7 21 (.ask 8 21 (.ask 15 22 (.ask 16 22 (.leaf 3768) (.leaf 3767)) (.leaf 3766)) (.ask 15 22 (.ask 16 22 (.leaf 3745) (.leaf 3744)) (.leaf 3743))) (.ask 15 22 (.ask 16 22 (.leaf 3722) (.leaf 3721)) (.leaf 3720)))

def part334 : Plan := (.ask 7 21 (.ask 8 21 (.ask 15 22 (.ask 16 22 (.leaf 3262) (.leaf 3261)) (.leaf 3260)) (.ask 15 22 (.ask 16 22 (.leaf 3239) (.leaf 3238)) (.leaf 3237))) (.ask 15 22 (.ask 16 22 (.leaf 3216) (.leaf 3215)) (.leaf 3214)))

def part335 : Plan := (.ask 7 21 (.ask 8 21 (.ask 15 22 (.ask 16 22 (.leaf 2756) (.leaf 2755)) (.leaf 2754)) (.ask 15 22 (.ask 16 22 (.leaf 2733) (.leaf 2732)) (.leaf 2731))) (.ask 15 22 (.ask 16 22 (.leaf 2710) (.leaf 2709)) (.leaf 2708)))

def part336 : Plan := (.ask 9 21 (.ask 11 21 (.ask 12 21 part328 part329) (.ask 10 21 part330 part331)) (.ask 12 20 (.ask 13 20 part332 part333) (.ask 11 20 part334 part335)))

def part337 : Plan := (.ask 4 21 (.ask 5 21 (.ask 15 22 (.ask 16 22 (.leaf 4205) (.leaf 4204)) (.leaf 4203)) (.ask 15 22 (.ask 16 22 (.leaf 4182) (.leaf 4181)) (.leaf 4180))) (.ask 3 21 (.ask 15 22 (.ask 16 22 (.leaf 4159) (.leaf 4158)) (.leaf 4157)) (.ask 15 22 (.ask 16 22 (.leaf 4136) (.leaf 4135)) (.leaf 4134))))

def part338 : Plan := (.ask 0 21 (.ask 1 21 (.ask 15 22 (.ask 16 22 (.leaf 4113) (.leaf 4112)) (.leaf 4111)) (.ask 15 22 (.ask 16 22 (.leaf 4090) (.leaf 4089)) (.leaf 4088))) (.ask 15 22 (.ask 16 22 (.leaf 4067) (.leaf 4066)) (.leaf 4065)))

def part339 : Plan := (.ask 4 21 (.ask 5 21 (.ask 15 22 (.ask 16 22 (.leaf 3699) (.leaf 3698)) (.leaf 3697)) (.ask 15 22 (.ask 16 22 (.leaf 3676) (.leaf 3675)) (.leaf 3674))) (.ask 3 21 (.ask 15 22 (.ask 16 22 (.leaf 3653) (.leaf 3652)) (.leaf 3651)) (.ask 15 22 (.ask 16 22 (.leaf 3630) (.leaf 3629)) (.leaf 3628))))

def part340 : Plan := (.ask 0 21 (.ask 1 21 (.ask 15 22 (.ask 16 22 (.leaf 3607) (.leaf 3606)) (.leaf 3605)) (.ask 15 22 (.ask 16 22 (.leaf 3584) (.leaf 3583)) (.leaf 3582))) (.ask 15 22 (.ask 16 22 (.leaf 3561) (.leaf 3560)) (.leaf 3559)))

def part341 : Plan := (.ask 4 21 (.ask 5 21 (.ask 15 22 (.ask 16 22 (.leaf 3193) (.leaf 3192)) (.leaf 3191)) (.ask 15 22 (.ask 16 22 (.leaf 3170) (.leaf 3169)) (.leaf 3168))) (.ask 3 21 (.ask 15 22 (.ask 16 22 (.leaf 3147) (.leaf 3146)) (.leaf 3145)) (.ask 15 22 (.ask 16 22 (.leaf 3124) (.leaf 3123)) (.leaf 3122))))

def part342 : Plan := (.ask 0 21 (.ask 1 21 (.ask 15 22 (.ask 16 22 (.leaf 3101) (.leaf 3100)) (.leaf 3099)) (.ask 15 22 (.ask 16 22 (.leaf 3078) (.leaf 3077)) (.leaf 3076))) (.ask 15 22 (.ask 16 22 (.leaf 3055) (.leaf 3054)) (.leaf 3053)))

def part343 : Plan := (.ask 4 21 (.ask 5 21 (.ask 15 22 (.ask 16 22 (.leaf 2687) (.leaf 2686)) (.leaf 2685)) (.ask 15 22 (.ask 16 22 (.leaf 2664) (.leaf 2663)) (.leaf 2662))) (.ask 3 21 (.ask 15 22 (.ask 16 22 (.leaf 2641) (.leaf 2640)) (.leaf 2639)) (.ask 15 22 (.ask 16 22 (.leaf 2618) (.leaf 2617)) (.leaf 2616))))

def part344 : Plan := (.ask 0 21 (.ask 1 21 (.ask 15 22 (.ask 16 22 (.leaf 2595) (.leaf 2594)) (.leaf 2593)) (.ask 15 22 (.ask 16 22 (.leaf 2572) (.leaf 2571)) (.leaf 2570))) (.ask 15 22 (.ask 16 22 (.leaf 2549) (.leaf 2548)) (.leaf 2547)))

def part345 : Plan := (.ask 12 20 (.ask 13 20 (.ask 2 21 part337 part338) (.ask 2 21 part339 part340)) (.ask 11 20 (.ask 2 21 part341 part342) (.ask 2 21 part343 part344)))

def part346 : Plan := (.ask 9 20 (.ask 9 21 (.ask 15 22 (.ask 16 22 (.leaf 2273) (.leaf 2272)) (.leaf 2271)) (.ask 15 22 (.ask 16 22 (.leaf 2250) (.leaf 2249)) (.leaf 2248))) (.ask 15 22 (.ask 16 22 (.leaf 1744) (.leaf 1743)) (.leaf 1742)))

def part347 : Plan := (.ask 9 20 (.ask 15 22 (.ask 16 22 (.leaf 2227) (.leaf 2226)) (.leaf 2225)) (.ask 15 22 (.ask 16 22 (.leaf 1721) (.leaf 1720)) (.leaf 1719)))

def part348 : Plan := (.ask 5 21 (.ask 6 21 (.ask 15 22 (.ask 16 22 (.leaf 2204) (.leaf 2203)) (.leaf 2202)) (.ask 15 22 (.ask 16 22 (.leaf 2181) (.leaf 2180)) (.leaf 2179))) (.ask 15 22 (.ask 16 22 (.leaf 2158) (.leaf 2157)) (.leaf 2156)))

def part349 : Plan := (.ask 5 21 (.ask 6 21 (.ask 15 22 (.ask 16 22 (.leaf 1698) (.leaf 1697)) (.leaf 1696)) (.ask 15 22 (.ask 16 22 (.leaf 1675) (.leaf 1674)) (.leaf 1673))) (.ask 15 22 (.ask 16 22 (.leaf 1652) (.leaf 1651)) (.leaf 1650)))

def part350 : Plan := (.ask 2 21 (.ask 3 21 (.ask 15 22 (.ask 16 22 (.leaf 2135) (.leaf 2134)) (.leaf 2133)) (.ask 15 22 (.ask 16 22 (.leaf 2112) (.leaf 2111)) (.leaf 2110))) (.ask 15 22 (.ask 16 22 (.leaf 2089) (.leaf 2088)) (.leaf 2087)))

def part351 : Plan := (.ask 0 21 (.ask 15 22 (.ask 16 22 (.leaf 2066) (.leaf 2065)) (.leaf 2064)) (.ask 15 22 (.ask 16 22 (.leaf 2043) (.leaf 2042)) (.leaf 2041)))

def part352 : Plan := (.ask 2 21 (.ask 3 21 (.ask 15 22 (.ask 16 22 (.leaf 1629) (.leaf 1628)) (.leaf 1627)) (.ask 15 22 (.ask 16 22 (.leaf 1606) (.leaf 1605)) (.leaf 1604))) (.ask 15 22 (.ask 16 22 (.leaf 1583) (.leaf 1582)) (.leaf 1581)))

def part353 : Plan := (.ask 0 21 (.ask 15 22 (.ask 16 22 (.leaf 1560) (.leaf 1559)) (.leaf 1558)) (.ask 15 22 (.ask 16 22 (.leaf 1537) (.leaf 1536)) (.leaf 1535)))

def part354 : Plan := (.ask 4 21 (.ask 7 21 (.ask 8 21 part346 part347) (.ask 9 20 part348 part349)) (.ask 9 20 (.ask 1 21 part350 part351) (.ask 1 21 part352 part353)))

def part355 : Plan := (.ask 7 20 (.ask 7 21 (.ask 15 22 (.ask 16 22 (.leaf 1215) (.leaf 1214)) (.leaf 1213)) (.ask 15 22 (.ask 16 22 (.leaf 1192) (.leaf 1191)) (.leaf 1190))) (.ask 15 22 (.ask 16 22 (.leaf 686) (.leaf 685)) (.leaf 684)))

def part356 : Plan := (.ask 6 20 (.ask 7 20 (.ask 15 22 (.ask 16 22 (.leaf 1169) (.leaf 1168)) (.leaf 1167)) (.ask 15 22 (.ask 16 22 (.leaf 663) (.leaf 662)) (.leaf 661))) (.ask 15 22 (.ask 16 22 (.leaf 157) (.leaf 156)) (.leaf 155)))

def part357 : Plan := (.ask 6 20 (.ask 7 20 (.ask 15 22 (.ask 16 22 (.leaf 1146) (.leaf 1145)) (.leaf 1144)) (.ask 15 22 (.ask 16 22 (.leaf 640) (.leaf 639)) (.leaf 638))) (.ask 15 22 (.ask 16 22 (.leaf 134) (.leaf 133)) (.leaf 132)))

def part358 : Plan := (.ask 6 20 (.ask 7 20 (.ask 15 22 (.ask 16 22 (.leaf 1123) (.leaf 1122)) (.leaf 1121)) (.ask 15 22 (.ask 16 22 (.leaf 617) (.leaf 616)) (.leaf 615))) (.ask 15 22 (.ask 16 22 (.leaf 111) (.leaf 110)) (.leaf 109)))

def part359 : Plan := (.ask 6 20 (.ask 7 20 (.ask 15 22 (.ask 16 22 (.leaf 1100) (.leaf 1099)) (.leaf 1098)) (.ask 15 22 (.ask 16 22 (.leaf 594) (.leaf 593)) (.leaf 592))) (.ask 15 22 (.ask 16 22 (.leaf 88) (.leaf 87)) (.leaf 86)))

def part360 : Plan := (.ask 6 20 (.ask 7 20 (.ask 15 22 (.ask 16 22 (.leaf 1077) (.leaf 1076)) (.leaf 1075)) (.ask 15 22 (.ask 16 22 (.leaf 571) (.leaf 570)) (.leaf 569))) (.ask 15 22 (.ask 16 22 (.leaf 65) (.leaf 64)) (.leaf 63)))

def part361 : Plan := (.ask 6 20 (.ask 7 20 (.ask 15 22 (.ask 16 22 (.leaf 1054) (.leaf 1053)) (.leaf 1052)) (.ask 15 22 (.ask 16 22 (.leaf 548) (.leaf 547)) (.leaf 546))) (.ask 15 22 (.ask 16 22 (.leaf 42) (.leaf 41)) (.leaf 40)))

def part362 : Plan := (.ask 6 20 (.ask 7 20 (.ask 15 22 (.ask 16 22 (.leaf 1031) (.leaf 1030)) (.leaf 1029)) (.ask 15 22 (.ask 16 22 (.leaf 525) (.leaf 524)) (.leaf 523))) (.ask 15 22 (.ask 16 22 (.leaf 19) (.leaf 18)) (.leaf 17)))

def part363 : Plan := (.ask 3 21 (.ask 5 21 (.ask 6 21 part355 part356) (.ask 4 21 part357 part358)) (.ask 1 21 (.ask 2 21 part359 part360) (.ask 0 21 part361 part362)))

def part364 : Plan := (.ask 17 22 (.ask 10 20 (.ask 6 21 part300 part309) (.ask 8 20 part318 part327)) (.ask 10 20 (.ask 6 21 part336 part345) (.ask 8 20 part354 part363)))

def part365 : Plan := (.ask 13 22 (.ask 13 21 (.ask 20 22 (.leaf 4386) (.ask 21 22 (.leaf 4385) (.leaf 4384))) (.ask 13 20 (.ask 20 22 (.leaf 4363) (.leaf 4362)) (.leaf 3857))) (.ask 13 20 (.ask 13 21 (.leaf 4383) (.ask 21 22 (.leaf 4361) (.leaf 4360))) (.ask 20 22 (.leaf 3856) (.ask 21 22 (.leaf 3855) (.leaf 3854)))))

def part366 : Plan := (.ask 10 22 (.ask 11 22 (.ask 13 20 (.ask 13 21 (.leaf 4382) (.leaf 4359)) (.leaf 3853)) (.ask 13 20 (.ask 13 21 (.leaf 4381) (.leaf 4358)) (.leaf 3852))) (.ask 13 20 (.ask 13 21 (.leaf 4380) (.leaf 4357)) (.leaf 3851)))

def part367 : Plan := (.ask 20 22 (.ask 12 20 (.ask 13 20 (.leaf 4340) (.ask 13 22 (.leaf 3834) (.leaf 3833))) (.ask 12 22 (.ask 13 22 (.leaf 3328) (.leaf 3327)) (.leaf 3326))) (.ask 12 22 (.ask 13 20 (.ask 13 22 (.leaf 4339) (.leaf 4338)) (.leaf 3832)) (.ask 12 20 (.ask 13 20 (.leaf 4337) (.leaf 3831)) (.leaf 3325))))

def part368 : Plan := (.ask 10 22 (.ask 11 22 (.ask 12 20 (.ask 13 20 (.leaf 4336) (.leaf 3830)) (.leaf 3324)) (.ask 12 20 (.ask 13 20 (.leaf 4335) (.leaf 3829)) (.leaf 3323))) (.ask 12 20 (.ask 13 20 (.leaf 4334) (.leaf 3828)) (.leaf 3322)))

def part369 : Plan := (.ask 13 20 (.ask 11 22 (.ask 13 22 (.ask 20 22 (.leaf 4317) (.leaf 4316)) (.ask 12 22 (.leaf 4315) (.leaf 4314))) (.ask 10 22 (.ask 21 22 (.leaf 4313) (.leaf 4312)) (.leaf 4311))) (.ask 11 22 (.ask 20 22 (.ask 13 22 (.leaf 3811) (.leaf 3810)) (.ask 12 22 (.leaf 3809) (.leaf 3808))) (.ask 10 22 (.ask 21 22 (.leaf 3807) (.leaf 3806)) (.leaf 3805))))

def part370 : Plan := (.ask 11 20 (.ask 11 22 (.ask 12 22 (.ask 13 22 (.leaf 3305) (.leaf 3304)) (.ask 20 22 (.leaf 3303) (.leaf 3302))) (.ask 10 22 (.ask 21 22 (.leaf 3301) (.leaf 3300)) (.leaf 3299))) (.ask 11 22 (.ask 12 22 (.ask 13 22 (.leaf 2799) (.leaf 2798)) (.leaf 2797)) (.ask 21 22 (.ask 20 22 (.leaf 2796) (.leaf 2795)) (.ask 10 22 (.leaf 2794) (.leaf 2793)))))

def part371 : Plan := (.ask 13 20 (.ask 11 22 (.ask 13 22 (.ask 20 22 (.leaf 4294) (.leaf 4293)) (.ask 12 22 (.leaf 4292) (.leaf 4291))) (.ask 10 22 (.leaf 4290) (.ask 21 22 (.leaf 4289) (.leaf 4288)))) (.ask 11 22 (.ask 20 22 (.ask 13 22 (.leaf 3788) (.leaf 3787)) (.ask 12 22 (.leaf 3786) (.leaf 3785))) (.ask 10 22 (.leaf 3784) (.ask 21 22 (.leaf 3783) (.leaf 3782)))))

def part372 : Plan := (.ask 11 20 (.ask 11 22 (.ask 12 22 (.ask 13 22 (.leaf 3282) (.leaf 3281)) (.ask 20 22 (.leaf 3280) (.leaf 3279))) (.ask 10 22 (.leaf 3278) (.ask 21 22 (.leaf 3277) (.leaf 3276)))) (.ask 11 22 (.ask 12 22 (.ask 13 22 (.leaf 2776) (.leaf 2775)) (.leaf 2774)) (.ask 10 22 (.ask 20 22 (.leaf 2773) (.leaf 2772)) (.ask 21 22 (.leaf 2771) (.leaf 2770)))))

def part373 : Plan := (.ask 11 21 (.ask 12 21 (.ask 12 22 part365 part366) (.ask 21 22 part367 part368)) (.ask 10 21 (.ask 12 20 part369 part370) (.ask 12 20 part371 part372)))

def part374 : Plan := (.ask 7 21 (.ask 8 21 (.ask 13 22 (.ask 20 22 (.leaf 4271) (.leaf 4270)) (.leaf 4269)) (.ask 13 22 (.ask 20 22 (.leaf 4248) (.leaf 4247)) (.leaf 4246))) (.ask 13 22 (.ask 20 22 (.leaf 4225) (.leaf 4224)) (.leaf 4223)))

def part375 : Plan := (.ask 7 21 (.ask 8 21 (.ask 13 22 (.leaf 3765) (.ask 20 22 (.leaf 3764) (.leaf 3763))) (.ask 13 22 (.leaf 3742) (.ask 20 22 (.leaf 3741) (.leaf 3740)))) (.ask 13 22 (.leaf 3719) (.ask 20 22 (.leaf 3718) (.leaf 3717))))

def part376 : Plan := (.ask 7 21 (.ask 8 21 (.ask 10 22 (.ask 11 22 (.leaf 4268) (.leaf 4267)) (.leaf 4266)) (.ask 10 22 (.ask 11 22 (.leaf 4245) (.leaf 4244)) (.leaf 4243))) (.ask 10 22 (.ask 11 22 (.leaf 4222) (.leaf 4221)) (.leaf 4220)))

def part377 : Plan := (.ask 7 21 (.ask 8 21 (.ask 10 22 (.ask 11 22 (.leaf 3762) (.leaf 3761)) (.leaf 3760)) (.ask 10 22 (.ask 11 22 (.leaf 3739) (.leaf 3738)) (.leaf 3737))) (.ask 10 22 (.ask 11 22 (.leaf 3716) (.leaf 3715)) (.leaf 3714)))

def part378 : Plan := (.ask 7 21 (.ask 8 21 (.ask 12 22 (.ask 13 22 (.leaf 3259) (.leaf 3258)) (.leaf 3257)) (.ask 12 22 (.ask 13 22 (.leaf 3236) (.leaf 3235)) (.leaf 3234))) (.ask 12 22 (.ask 13 22 (.leaf 3213) (.leaf 3212)) (.leaf 3211)))

def part379 : Plan := (.ask 7 21 (.ask 8 21 (.ask 10 22 (.ask 11 22 (.leaf 3256) (.leaf 3255)) (.leaf 3254)) (.ask 10 22 (.ask 11 22 (.leaf 3233) (.leaf 3232)) (.leaf 3231))) (.ask 10 22 (.ask 11 22 (.leaf 3210) (.leaf 3209)) (.leaf 3208)))

def part380 : Plan := (.ask 7 21 (.ask 8 21 (.ask 12 22 (.ask 13 22 (.leaf 2753) (.leaf 2752)) (.leaf 2751)) (.ask 12 22 (.ask 13 22 (.leaf 2730) (.leaf 2729)) (.leaf 2728))) (.ask 12 22 (.ask 13 22 (.leaf 2707) (.leaf 2706)) (.leaf 2705)))

def part381 : Plan := (.ask 7 21 (.ask 8 21 (.ask 10 22 (.ask 20 22 (.leaf 2750) (.leaf 2749)) (.leaf 2748)) (.ask 10 22 (.ask 20 22 (.leaf 2727) (.leaf 2726)) (.leaf 2725))) (.ask 10 22 (.ask 20 22 (.leaf 2704) (.leaf 2703)) (.leaf 2702)))

def part382 : Plan := (.ask 12 20 (.ask 12 22 (.ask 13 20 part374 part375) (.ask 13 20 part376 part377)) (.ask 11 20 (.ask 20 22 part378 part379) (.ask 11 22 part380 part381)))

def part383 : Plan := (.ask 4 21 (.ask 5 21 (.ask 13 22 (.ask 20 22 (.leaf 4202) (.leaf 4201)) (.leaf 4200)) (.ask 13 22 (.ask 20 22 (.leaf 4179) (.leaf 4178)) (.leaf 4177))) (.ask 3 21 (.ask 13 22 (.ask 20 22 (.leaf 4156) (.leaf 4155)) (.leaf 4154)) (.ask 13 22 (.ask 20 22 (.leaf 4133) (.leaf 4132)) (.leaf 4131))))

def part384 : Plan := (.ask 0 21 (.ask 1 21 (.ask 13 22 (.ask 20 22 (.leaf 4110) (.leaf 4109)) (.leaf 4108)) (.ask 13 22 (.ask 20 22 (.leaf 4087) (.leaf 4086)) (.leaf 4085))) (.ask 13 22 (.ask 20 22 (.leaf 4064) (.leaf 4063)) (.leaf 4062)))

def part385 : Plan := (.ask 4 21 (.ask 5 21 (.ask 13 22 (.leaf 3696) (.ask 20 22 (.leaf 3695) (.leaf 3694))) (.ask 13 22 (.leaf 3673) (.ask 20 22 (.leaf 3672) (.leaf 3671)))) (.ask 3 21 (.ask 13 22 (.leaf 3650) (.ask 20 22 (.leaf 3649) (.leaf 3648))) (.ask 13 22 (.leaf 3627) (.ask 20 22 (.leaf 3626) (.leaf 3625)))))

def part386 : Plan := (.ask 0 21 (.ask 1 21 (.ask 13 22 (.leaf 3604) (.ask 20 22 (.leaf 3603) (.leaf 3602))) (.ask 13 22 (.leaf 3581) (.ask 20 22 (.leaf 3580) (.leaf 3579)))) (.ask 13 22 (.leaf 3558) (.ask 20 22 (.leaf 3557) (.leaf 3556))))

def part387 : Plan := (.ask 4 21 (.ask 5 21 (.ask 10 22 (.ask 11 22 (.leaf 4199) (.leaf 4198)) (.leaf 4197)) (.ask 10 22 (.ask 11 22 (.leaf 4176) (.leaf 4175)) (.leaf 4174))) (.ask 3 21 (.ask 10 22 (.ask 11 22 (.leaf 4153) (.leaf 4152)) (.leaf 4151)) (.ask 10 22 (.ask 11 22 (.leaf 4130) (.leaf 4129)) (.leaf 4128))))

def part388 : Plan := (.ask 0 21 (.ask 1 21 (.ask 10 22 (.ask 11 22 (.leaf 4107) (.leaf 4106)) (.leaf 4105)) (.ask 10 22 (.ask 11 22 (.leaf 4084) (.leaf 4083)) (.leaf 4082))) (.ask 10 22 (.ask 11 22 (.leaf 4061) (.leaf 4060)) (.leaf 4059)))

def part389 : Plan := (.ask 4 21 (.ask 5 21 (.ask 10 22 (.ask 11 22 (.leaf 3693) (.leaf 3692)) (.leaf 3691)) (.ask 10 22 (.ask 11 22 (.leaf 3670) (.leaf 3669)) (.leaf 3668))) (.ask 3 21 (.ask 10 22 (.ask 11 22 (.leaf 3647) (.leaf 3646)) (.leaf 3645)) (.ask 10 22 (.ask 11 22 (.leaf 3624) (.leaf 3623)) (.leaf 3622))))

def part390 : Plan := (.ask 0 21 (.ask 1 21 (.ask 10 22 (.ask 11 22 (.leaf 3601) (.leaf 3600)) (.leaf 3599)) (.ask 10 22 (.ask 11 22 (.leaf 3578) (.leaf 3577)) (.leaf 3576))) (.ask 10 22 (.ask 11 22 (.leaf 3555) (.leaf 3554)) (.leaf 3553)))

def part391 : Plan := (.ask 12 22 (.ask 13 20 (.ask 2 21 part383 part384) (.ask 2 21 part385 part386)) (.ask 13 20 (.ask 2 21 part387 part388) (.ask 2 21 part389 part390)))

def part392 : Plan := (.ask 4 21 (.ask 5 21 (.ask 12 22 (.ask 13 22 (.leaf 3190) (.leaf 3189)) (.leaf 3188)) (.ask 12 22 (.ask 13 22 (.leaf 3167) (.leaf 3166)) (.leaf 3165))) (.ask 3 21 (.ask 12 22 (.ask 13 22 (.leaf 3144) (.leaf 3143)) (.leaf 3142)) (.ask 12 22 (.ask 13 22 (.leaf 3121) (.leaf 3120)) (.leaf 3119))))

def part393 : Plan := (.ask 0 21 (.ask 1 21 (.ask 12 22 (.ask 13 22 (.leaf 3098) (.leaf 3097)) (.leaf 3096)) (.ask 12 22 (.ask 13 22 (.leaf 3075) (.leaf 3074)) (.leaf 3073))) (.ask 12 22 (.ask 13 22 (.leaf 3052) (.leaf 3051)) (.leaf 3050)))

def part394 : Plan := (.ask 4 21 (.ask 5 21 (.ask 10 22 (.ask 11 22 (.leaf 3187) (.leaf 3186)) (.leaf 3185)) (.ask 10 22 (.ask 11 22 (.leaf 3164) (.leaf 3163)) (.leaf 3162))) (.ask 3 21 (.ask 10 22 (.ask 11 22 (.leaf 3141) (.leaf 3140)) (.leaf 3139)) (.ask 10 22 (.ask 11 22 (.leaf 3118) (.leaf 3117)) (.leaf 3116))))

def part395 : Plan := (.ask 0 21 (.ask 1 21 (.ask 10 22 (.ask 11 22 (.leaf 3095) (.leaf 3094)) (.leaf 3093)) (.ask 10 22 (.ask 11 22 (.leaf 3072) (.leaf 3071)) (.leaf 3070))) (.ask 10 22 (.ask 11 22 (.leaf 3049) (.leaf 3048)) (.leaf 3047)))

def part396 : Plan := (.ask 4 21 (.ask 5 21 (.ask 12 22 (.ask 13 22 (.leaf 2684) (.leaf 2683)) (.leaf 2682)) (.ask 12 22 (.ask 13 22 (.leaf 2661) (.leaf 2660)) (.leaf 2659))) (.ask 3 21 (.ask 12 22 (.ask 13 22 (.leaf 2638) (.leaf 2637)) (.leaf 2636)) (.ask 12 22 (.ask 13 22 (.leaf 2615) (.leaf 2614)) (.leaf 2613))))

def part397 : Plan := (.ask 0 21 (.ask 1 21 (.ask 12 22 (.ask 13 22 (.leaf 2592) (.leaf 2591)) (.leaf 2590)) (.ask 12 22 (.ask 13 22 (.leaf 2569) (.leaf 2568)) (.leaf 2567))) (.ask 12 22 (.ask 13 22 (.leaf 2546) (.leaf 2545)) (.leaf 2544)))

def part398 : Plan := (.ask 4 21 (.ask 5 21 (.ask 10 22 (.ask 20 22 (.leaf 2681) (.leaf 2680)) (.leaf 2679)) (.ask 10 22 (.ask 20 22 (.leaf 2658) (.leaf 2657)) (.leaf 2656))) (.ask 3 21 (.ask 10 22 (.ask 20 22 (.leaf 2635) (.leaf 2634)) (.leaf 2633)) (.ask 10 22 (.ask 20 22 (.leaf 2612) (.leaf 2611)) (.leaf 2610))))

def part399 : Plan := (.ask 0 21 (.ask 1 21 (.ask 10 22 (.ask 20 22 (.leaf 2589) (.leaf 2588)) (.leaf 2587)) (.ask 10 22 (.ask 20 22 (.leaf 2566) (.leaf 2565)) (.leaf 2564))) (.ask 10 22 (.ask 20 22 (.leaf 2543) (.leaf 2542)) (.leaf 2541)))

def part400 : Plan := (.ask 11 20 (.ask 20 22 (.ask 2 21 part392 part393) (.ask 2 21 part394 part395)) (.ask 11 22 (.ask 2 21 part396 part397) (.ask 2 21 part398 part399)))

def part401 : Plan := (.ask 9 20 (.ask 9 21 (.ask 12 22 (.ask 13 22 (.leaf 2270) (.leaf 2269)) (.leaf 2268)) (.ask 12 22 (.ask 13 22 (.leaf 2247) (.leaf 2246)) (.leaf 2245))) (.ask 12 22 (.ask 13 22 (.leaf 1741) (.leaf 1740)) (.leaf 1739)))

def part402 : Plan := (.ask 9 20 (.ask 12 22 (.ask 13 22 (.leaf 2224) (.leaf 2223)) (.leaf 2222)) (.ask 12 22 (.ask 13 22 (.leaf 1718) (.leaf 1717)) (.leaf 1716)))

def part403 : Plan := (.ask 9 21 (.ask 20 22 (.ask 10 22 (.leaf 2267) (.leaf 2266)) (.ask 21 22 (.leaf 2265) (.leaf 2264))) (.ask 9 20 (.ask 10 22 (.leaf 2244) (.ask 20 22 (.leaf 2243) (.leaf 2242))) (.ask 10 22 (.leaf 1738) (.leaf 1737))))

def part404 : Plan := (.ask 9 20 (.ask 10 22 (.leaf 2221) (.ask 20 22 (.leaf 2220) (.leaf 2219))) (.ask 10 22 (.leaf 1715) (.leaf 1714)))

def part405 : Plan := (.ask 5 21 (.ask 6 21 (.ask 12 22 (.ask 13 22 (.leaf 2201) (.leaf 2200)) (.leaf 2199)) (.ask 12 22 (.ask 13 22 (.leaf 2178) (.leaf 2177)) (.leaf 2176))) (.ask 12 22 (.ask 13 22 (.leaf 2155) (.leaf 2154)) (.leaf 2153)))

def part406 : Plan := (.ask 5 21 (.ask 6 21 (.ask 10 22 (.leaf 2198) (.ask 20 22 (.leaf 2197) (.leaf 2196))) (.ask 10 22 (.leaf 2175) (.ask 20 22 (.leaf 2174) (.leaf 2173)))) (.ask 10 22 (.leaf 2152) (.ask 20 22 (.leaf 2151) (.leaf 2150))))

def part407 : Plan := (.ask 5 21 (.ask 6 21 (.ask 12 22 (.ask 13 22 (.leaf 1695) (.leaf 1694)) (.leaf 1693)) (.ask 12 22 (.ask 13 22 (.leaf 1672) (.leaf 1671)) (.leaf 1670))) (.ask 12 22 (.ask 13 22 (.leaf 1649) (.leaf 1648)) (.leaf 1647)))

def part408 : Plan := (.ask 10 22 (.ask 5 21 (.ask 6 21 (.leaf 1692) (.leaf 1669)) (.leaf 1646)) (.ask 5 21 (.ask 6 21 (.leaf 1691) (.leaf 1668)) (.leaf 1645)))

def part409 : Plan := (.ask 7 21 (.ask 11 22 (.ask 8 21 part401 part402) (.ask 8 21 part403 part404)) (.ask 9 20 (.ask 11 22 part405 part406) (.ask 11 22 part407 part408)))

def part410 : Plan := (.ask 2 21 (.ask 3 21 (.ask 12 22 (.ask 13 22 (.leaf 2132) (.leaf 2131)) (.leaf 2130)) (.ask 12 22 (.ask 13 22 (.leaf 2109) (.leaf 2108)) (.leaf 2107))) (.ask 12 22 (.ask 13 22 (.leaf 2086) (.leaf 2085)) (.leaf 2084)))

def part411 : Plan := (.ask 0 21 (.ask 12 22 (.ask 13 22 (.leaf 2063) (.leaf 2062)) (.leaf 2061)) (.ask 12 22 (.ask 13 22 (.leaf 2040) (.leaf 2039)) (.leaf 2038)))

def part412 : Plan := (.ask 2 21 (.ask 3 21 (.ask 10 22 (.leaf 2129) (.ask 20 22 (.leaf 2128) (.leaf 2127))) (.ask 10 22 (.leaf 2106) (.ask 20 22 (.leaf 2105) (.leaf 2104)))) (.ask 10 22 (.leaf 2083) (.ask 20 22 (.leaf 2082) (.leaf 2081))))

def part413 : Plan := (.ask 0 21 (.ask 10 22 (.leaf 2060) (.ask 20 22 (.leaf 2059) (.leaf 2058))) (.ask 10 22 (.leaf 2037) (.ask 20 22 (.leaf 2036) (.leaf 2035))))

def part414 : Plan := (.ask 2 21 (.ask 3 21 (.ask 12 22 (.ask 13 22 (.leaf 1626) (.leaf 1625)) (.leaf 1624)) (.ask 12 22 (.ask 13 22 (.leaf 1603) (.leaf 1602)) (.leaf 1601))) (.ask 12 22 (.ask 13 22 (.leaf 1580) (.leaf 1579)) (.leaf 1578)))

def part415 : Plan := (.ask 10 22 (.ask 2 21 (.ask 3 21 (.leaf 1623) (.leaf 1600)) (.leaf 1577)) (.ask 2 21 (.ask 3 21 (.leaf 1622) (.leaf 1599)) (.leaf 1576)))

def part416 : Plan := (.ask 11 22 (.ask 12 22 (.ask 13 22 (.leaf 1557) (.leaf 1556)) (.leaf 1555)) (.ask 10 22 (.leaf 1554) (.leaf 1553)))

def part417 : Plan := (.ask 11 22 (.ask 12 22 (.ask 13 22 (.leaf 1534) (.leaf 1533)) (.leaf 1532)) (.ask 10 22 (.leaf 1531) (.leaf 1530)))

def part418 : Plan := (.ask 9 20 (.ask 11 22 (.ask 1 21 part410 part411) (.ask 1 21 part412 part413)) (.ask 1 21 (.ask 11 22 part414 part415) (.ask 0 21 part416 part417)))

def part419 : Plan := (.ask 7 20 (.ask 7 21 (.ask 12 22 (.ask 13 22 (.leaf 1212) (.leaf 1211)) (.leaf 1210)) (.ask 12 22 (.ask 13 22 (.leaf 1189) (.leaf 1188)) (.leaf 1187))) (.ask 12 22 (.ask 13 22 (.leaf 683) (.leaf 682)) (.leaf 681)))

def part420 : Plan := (.ask 10 22 (.ask 7 20 (.ask 7 21 (.leaf 1209) (.leaf 1186)) (.leaf 680)) (.ask 7 20 (.ask 7 21 (.leaf 1208) (.leaf 1185)) (.leaf 679)))

def part421 : Plan := (.ask 6 20 (.ask 7 20 (.ask 12 22 (.ask 13 22 (.leaf 1166) (.leaf 1165)) (.leaf 1164)) (.ask 12 22 (.ask 13 22 (.leaf 660) (.leaf 659)) (.leaf 658))) (.ask 12 22 (.ask 13 22 (.leaf 154) (.leaf 153)) (.leaf 152)))

def part422 : Plan := (.ask 10 22 (.ask 6 20 (.ask 7 20 (.leaf 1163) (.leaf 657)) (.leaf 151)) (.ask 6 20 (.ask 7 20 (.leaf 1162) (.leaf 656)) (.leaf 150)))

def part423 : Plan := (.ask 6 20 (.ask 7 20 (.ask 12 22 (.ask 13 22 (.leaf 1143) (.leaf 1142)) (.leaf 1141)) (.ask 12 22 (.ask 13 22 (.leaf 637) (.leaf 636)) (.leaf 635))) (.ask 12 22 (.ask 13 22 (.leaf 131) (.leaf 130)) (.leaf 129)))

def part424 : Plan := (.ask 10 22 (.ask 6 20 (.ask 7 20 (.leaf 1140) (.leaf 634)) (.leaf 128)) (.ask 6 20 (.ask 7 20 (.leaf 1139) (.leaf 633)) (.leaf 127)))

def part425 : Plan := (.ask 6 20 (.ask 7 20 (.ask 12 22 (.ask 13 22 (.leaf 1120) (.leaf 1119)) (.leaf 1118)) (.ask 12 22 (.ask 13 22 (.leaf 614) (.leaf 613)) (.leaf 612))) (.ask 12 22 (.ask 13 22 (.leaf 108) (.leaf 107)) (.leaf 106)))

def part426 : Plan := (.ask 10 22 (.ask 6 20 (.ask 7 20 (.leaf 1117) (.leaf 611)) (.leaf 105)) (.ask 6 20 (.ask 7 20 (.leaf 1116) (.leaf 610)) (.leaf 104)))

def part427 : Plan := (.ask 5 21 (.ask 6 21 (.ask 11 22 part419 part420) (.ask 11 22 part421 part422)) (.ask 4 21 (.ask 11 22 part423 part424) (.ask 11 22 part425 part426)))

def part428 : Plan := (.ask 6 20 (.ask 7 20 (.ask 12 22 (.ask 13 22 (.leaf 1097) (.leaf 1096)) (.leaf 1095)) (.ask 12 22 (.ask 13 22 (.leaf 591) (.leaf 590)) (.leaf 589))) (.ask 12 22 (.ask 13 22 (.leaf 85) (.leaf 84)) (.leaf 83)))

def part429 : Plan := (.ask 10 22 (.ask 6 20 (.ask 7 20 (.leaf 1094) (.leaf 588)) (.leaf 82)) (.ask 6 20 (.ask 7 20 (.leaf 1093) (.leaf 587)) (.leaf 81)))

def part430 : Plan := (.ask 6 20 (.ask 7 20 (.ask 12 22 (.ask 13 22 (.leaf 1074) (.leaf 1073)) (.leaf 1072)) (.ask 12 22 (.ask 13 22 (.leaf 568) (.leaf 567)) (.leaf 566))) (.ask 12 22 (.ask 13 22 (.leaf 62) (.leaf 61)) (.leaf 60)))

def part431 : Plan := (.ask 10 22 (.ask 6 20 (.ask 7 20 (.leaf 1071) (.leaf 565)) (.leaf 59)) (.ask 6 20 (.ask 7 20 (.leaf 1070) (.leaf 564)) (.leaf 58)))

def part432 : Plan := (.ask 6 20 (.ask 7 20 (.ask 12 22 (.ask 13 22 (.leaf 1051) (.leaf 1050)) (.leaf 1049)) (.ask 12 22 (.ask 13 22 (.leaf 545) (.leaf 544)) (.leaf 543))) (.ask 12 22 (.ask 13 22 (.leaf 39) (.leaf 38)) (.leaf 37)))

def part433 : Plan := (.ask 10 22 (.ask 6 20 (.ask 7 20 (.leaf 1048) (.leaf 542)) (.leaf 36)) (.ask 6 20 (.ask 7 20 (.leaf 1047) (.leaf 541)) (.leaf 35)))

def part434 : Plan := (.ask 6 20 (.ask 7 20 (.ask 12 22 (.ask 13 22 (.leaf 1028) (.leaf 1027)) (.leaf 1026)) (.ask 12 22 (.ask 13 22 (.leaf 522) (.leaf 521)) (.leaf 520))) (.ask 12 22 (.ask 13 22 (.leaf 16) (.leaf 15)) (.leaf 14)))

def part435 : Plan := (.ask 10 22 (.ask 6 20 (.ask 7 20 (.leaf 1025) (.leaf 519)) (.leaf 13)) (.ask 6 20 (.ask 7 20 (.leaf 1024) (.leaf 518)) (.leaf 12)))

def part436 : Plan := (.ask 1 21 (.ask 2 21 (.ask 11 22 part428 part429) (.ask 11 22 part430 part431)) (.ask 0 21 (.ask 11 22 part432 part433) (.ask 11 22 part434 part435)))

def part437 : Plan := (.ask 10 20 (.ask 6 21 (.ask 9 21 part373 part382) (.ask 12 20 part391 part400)) (.ask 8 20 (.ask 4 21 part409 part418) (.ask 3 21 part427 part436)))

def part438 : Plan := (.ask 7 22 (.ask 8 22 (.ask 13 20 (.ask 13 21 (.leaf 4379) (.leaf 4356)) (.leaf 3850)) (.ask 13 20 (.ask 13 21 (.leaf 4378) (.leaf 4355)) (.leaf 3849))) (.ask 13 20 (.ask 13 21 (.leaf 4377) (.leaf 4354)) (.leaf 3848)))

def part439 : Plan := (.ask 5 22 (.ask 13 20 (.ask 13 21 (.leaf 4376) (.leaf 4353)) (.leaf 3847)) (.ask 13 20 (.ask 13 21 (.leaf 4375) (.leaf 4352)) (.leaf 3846)))

def part440 : Plan := (.ask 7 22 (.ask 8 22 (.ask 12 20 (.ask 13 20 (.leaf 4333) (.leaf 3827)) (.leaf 3321)) (.ask 12 20 (.ask 13 20 (.leaf 4332) (.leaf 3826)) (.leaf 3320))) (.ask 12 20 (.ask 13 20 (.leaf 4331) (.leaf 3825)) (.leaf 3319)))

def part441 : Plan := (.ask 5 22 (.ask 12 20 (.ask 13 20 (.leaf 4330) (.leaf 3824)) (.leaf 3318)) (.ask 12 20 (.ask 13 20 (.leaf 4329) (.leaf 3823)) (.leaf 3317)))

def part442 : Plan := (.ask 13 20 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 4310) (.leaf 4309)) (.leaf 4308)) (.ask 5 22 (.leaf 4307) (.leaf 4306))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3804) (.leaf 3803)) (.leaf 3802)) (.ask 5 22 (.leaf 3801) (.leaf 3800))))

def part443 : Plan := (.ask 11 20 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3298) (.leaf 3297)) (.leaf 3296)) (.ask 5 22 (.leaf 3295) (.leaf 3294))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 2792) (.leaf 2791)) (.leaf 2790)) (.ask 5 22 (.leaf 2789) (.leaf 2788))))

def part444 : Plan := (.ask 13 20 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 4287) (.leaf 4286)) (.leaf 4285)) (.ask 5 22 (.leaf 4284) (.leaf 4283))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3781) (.leaf 3780)) (.leaf 3779)) (.ask 5 22 (.leaf 3778) (.leaf 3777))))

def part445 : Plan := (.ask 11 20 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3275) (.leaf 3274)) (.leaf 3273)) (.ask 5 22 (.leaf 3272) (.leaf 3271))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 2769) (.leaf 2768)) (.leaf 2767)) (.ask 5 22 (.leaf 2766) (.leaf 2765))))

def part446 : Plan := (.ask 11 21 (.ask 12 21 (.ask 6 22 part438 part439) (.ask 6 22 part440 part441)) (.ask 10 21 (.ask 12 20 part442 part443) (.ask 12 20 part444 part445)))

def part447 : Plan := (.ask 8 22 (.ask 8 21 (.ask 21 22 (.leaf 4265) (.leaf 4264)) (.ask 7 21 (.leaf 4242) (.leaf 4219))) (.ask 21 22 (.ask 7 21 (.leaf 4241) (.leaf 4218)) (.ask 8 21 (.leaf 4263) (.leaf 4240))))

def part448 : Plan := (.ask 6 22 (.ask 7 21 (.ask 8 21 (.leaf 4262) (.leaf 4239)) (.ask 21 22 (.leaf 4217) (.leaf 4216))) (.ask 5 22 (.ask 7 21 (.ask 8 21 (.leaf 4261) (.leaf 4238)) (.leaf 4215)) (.ask 7 21 (.ask 8 21 (.leaf 4260) (.leaf 4237)) (.leaf 4214))))

def part449 : Plan := (.ask 8 22 (.ask 8 21 (.ask 21 22 (.leaf 3759) (.leaf 3758)) (.ask 7 21 (.leaf 3736) (.leaf 3713))) (.ask 21 22 (.ask 7 21 (.leaf 3735) (.leaf 3712)) (.ask 8 21 (.leaf 3757) (.leaf 3734))))

def part450 : Plan := (.ask 6 22 (.ask 7 21 (.ask 8 21 (.leaf 3756) (.leaf 3733)) (.ask 21 22 (.leaf 3711) (.leaf 3710))) (.ask 5 22 (.ask 7 21 (.ask 8 21 (.leaf 3755) (.leaf 3732)) (.leaf 3709)) (.ask 7 21 (.ask 8 21 (.leaf 3754) (.leaf 3731)) (.leaf 3708))))

def part451 : Plan := (.ask 8 22 (.ask 8 21 (.ask 21 22 (.leaf 3253) (.leaf 3252)) (.ask 7 21 (.leaf 3230) (.leaf 3207))) (.ask 21 22 (.ask 7 21 (.leaf 3229) (.leaf 3206)) (.ask 8 21 (.leaf 3251) (.leaf 3228))))

def part452 : Plan := (.ask 6 22 (.ask 7 21 (.ask 8 21 (.leaf 3250) (.leaf 3227)) (.ask 21 22 (.leaf 3205) (.leaf 3204))) (.ask 5 22 (.ask 7 21 (.ask 8 21 (.leaf 3249) (.leaf 3226)) (.leaf 3203)) (.ask 7 21 (.ask 8 21 (.leaf 3248) (.leaf 3225)) (.leaf 3202))))

def part453 : Plan := (.ask 8 22 (.ask 8 21 (.ask 21 22 (.leaf 2747) (.leaf 2746)) (.ask 7 21 (.leaf 2724) (.leaf 2701))) (.ask 21 22 (.ask 7 21 (.leaf 2723) (.leaf 2700)) (.ask 8 21 (.leaf 2745) (.leaf 2722))))

def part454 : Plan := (.ask 6 22 (.ask 7 21 (.ask 8 21 (.leaf 2744) (.leaf 2721)) (.ask 21 22 (.leaf 2699) (.leaf 2698))) (.ask 5 22 (.ask 7 21 (.ask 8 21 (.leaf 2743) (.leaf 2720)) (.leaf 2697)) (.ask 7 21 (.ask 8 21 (.leaf 2742) (.leaf 2719)) (.leaf 2696))))

def part455 : Plan := (.ask 12 20 (.ask 13 20 (.ask 7 22 part447 part448) (.ask 7 22 part449 part450)) (.ask 11 20 (.ask 7 22 part451 part452) (.ask 7 22 part453 part454)))

def part456 : Plan := (.ask 4 21 (.ask 5 21 (.ask 7 22 (.ask 8 22 (.leaf 4196) (.leaf 4195)) (.leaf 4194)) (.ask 7 22 (.ask 8 22 (.leaf 4173) (.leaf 4172)) (.leaf 4171))) (.ask 7 22 (.ask 8 22 (.leaf 4150) (.leaf 4149)) (.leaf 4148)))

def part457 : Plan := (.ask 5 22 (.ask 5 21 (.ask 21 22 (.leaf 4193) (.leaf 4192)) (.ask 4 21 (.leaf 4170) (.leaf 4147))) (.ask 21 22 (.ask 4 21 (.leaf 4169) (.leaf 4146)) (.ask 5 21 (.leaf 4191) (.leaf 4168))))

def part458 : Plan := (.ask 2 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 4127) (.leaf 4126)) (.leaf 4125)) (.ask 5 22 (.leaf 4124) (.leaf 4123))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 4104) (.leaf 4103)) (.leaf 4102)) (.ask 5 22 (.leaf 4101) (.leaf 4100))))

def part459 : Plan := (.ask 0 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 4081) (.leaf 4080)) (.leaf 4079)) (.ask 5 22 (.leaf 4078) (.leaf 4077))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 4058) (.leaf 4057)) (.leaf 4056)) (.ask 5 22 (.leaf 4055) (.leaf 4054))))

def part460 : Plan := (.ask 4 21 (.ask 5 21 (.ask 7 22 (.ask 8 22 (.leaf 3690) (.leaf 3689)) (.leaf 3688)) (.ask 7 22 (.ask 8 22 (.leaf 3667) (.leaf 3666)) (.leaf 3665))) (.ask 7 22 (.ask 8 22 (.leaf 3644) (.leaf 3643)) (.leaf 3642)))

def part461 : Plan := (.ask 5 22 (.ask 5 21 (.ask 21 22 (.leaf 3687) (.leaf 3686)) (.ask 4 21 (.leaf 3664) (.leaf 3641))) (.ask 21 22 (.ask 4 21 (.leaf 3663) (.leaf 3640)) (.ask 5 21 (.leaf 3685) (.leaf 3662))))

def part462 : Plan := (.ask 2 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3621) (.leaf 3620)) (.leaf 3619)) (.ask 5 22 (.leaf 3618) (.leaf 3617))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3598) (.leaf 3597)) (.leaf 3596)) (.ask 5 22 (.leaf 3595) (.leaf 3594))))

def part463 : Plan := (.ask 0 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3575) (.leaf 3574)) (.leaf 3573)) (.ask 5 22 (.leaf 3572) (.leaf 3571))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3552) (.leaf 3551)) (.leaf 3550)) (.ask 5 22 (.leaf 3549) (.leaf 3548))))

def part464 : Plan := (.ask 13 20 (.ask 3 21 (.ask 6 22 part456 part457) (.ask 1 21 part458 part459)) (.ask 3 21 (.ask 6 22 part460 part461) (.ask 1 21 part462 part463)))

def part465 : Plan := (.ask 4 21 (.ask 5 21 (.ask 7 22 (.ask 8 22 (.leaf 3184) (.leaf 3183)) (.leaf 3182)) (.ask 7 22 (.ask 8 22 (.leaf 3161) (.leaf 3160)) (.leaf 3159))) (.ask 7 22 (.ask 8 22 (.leaf 3138) (.leaf 3137)) (.leaf 3136)))

def part466 : Plan := (.ask 5 22 (.ask 5 21 (.ask 21 22 (.leaf 3181) (.leaf 3180)) (.ask 4 21 (.leaf 3158) (.leaf 3135))) (.ask 21 22 (.ask 4 21 (.leaf 3157) (.leaf 3134)) (.ask 5 21 (.leaf 3179) (.leaf 3156))))

def part467 : Plan := (.ask 2 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3115) (.leaf 3114)) (.leaf 3113)) (.ask 5 22 (.leaf 3112) (.leaf 3111))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3092) (.leaf 3091)) (.leaf 3090)) (.ask 5 22 (.leaf 3089) (.leaf 3088))))

def part468 : Plan := (.ask 0 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3069) (.leaf 3068)) (.leaf 3067)) (.ask 5 22 (.leaf 3066) (.leaf 3065))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 3046) (.leaf 3045)) (.leaf 3044)) (.ask 5 22 (.leaf 3043) (.leaf 3042))))

def part469 : Plan := (.ask 4 21 (.ask 5 21 (.ask 7 22 (.ask 8 22 (.leaf 2678) (.leaf 2677)) (.leaf 2676)) (.ask 7 22 (.ask 8 22 (.leaf 2655) (.leaf 2654)) (.leaf 2653))) (.ask 7 22 (.ask 8 22 (.leaf 2632) (.leaf 2631)) (.leaf 2630)))

def part470 : Plan := (.ask 5 22 (.ask 5 21 (.ask 21 22 (.leaf 2675) (.leaf 2674)) (.ask 4 21 (.leaf 2652) (.leaf 2629))) (.ask 21 22 (.ask 4 21 (.leaf 2651) (.leaf 2628)) (.ask 5 21 (.leaf 2673) (.leaf 2650))))

def part471 : Plan := (.ask 2 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 2609) (.leaf 2608)) (.leaf 2607)) (.ask 5 22 (.leaf 2606) (.leaf 2605))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 2586) (.leaf 2585)) (.leaf 2584)) (.ask 5 22 (.leaf 2583) (.leaf 2582))))

def part472 : Plan := (.ask 0 21 (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 2563) (.leaf 2562)) (.leaf 2561)) (.ask 5 22 (.leaf 2560) (.leaf 2559))) (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 2540) (.leaf 2539)) (.leaf 2538)) (.ask 5 22 (.leaf 2537) (.leaf 2536))))

def part473 : Plan := (.ask 11 20 (.ask 3 21 (.ask 6 22 part465 part466) (.ask 1 21 part467 part468)) (.ask 3 21 (.ask 6 22 part469 part470) (.ask 1 21 part471 part472)))

def part474 : Plan := (.ask 8 22 (.ask 21 22 (.ask 8 21 (.leaf 2241) (.leaf 2218)) (.ask 9 21 (.leaf 2263) (.leaf 2240))) (.ask 8 21 (.ask 9 21 (.leaf 2262) (.leaf 2239)) (.ask 21 22 (.leaf 2217) (.leaf 2216))))

def part475 : Plan := (.ask 5 22 (.ask 6 22 (.ask 8 21 (.ask 9 21 (.leaf 2261) (.leaf 2238)) (.leaf 2215)) (.ask 8 21 (.ask 9 21 (.leaf 2260) (.leaf 2237)) (.leaf 2214))) (.ask 8 21 (.ask 9 21 (.leaf 2259) (.leaf 2236)) (.leaf 2213)))

def part476 : Plan := (.ask 21 22 (.ask 7 22 (.ask 8 22 (.leaf 2195) (.leaf 2194)) (.leaf 2193)) (.ask 5 22 (.ask 6 22 (.leaf 2192) (.leaf 2191)) (.leaf 2190)))

def part477 : Plan := (.ask 6 22 (.ask 7 22 (.ask 8 22 (.leaf 2172) (.leaf 2171)) (.leaf 2170)) (.ask 5 22 (.ask 21 22 (.leaf 2169) (.leaf 2168)) (.leaf 2167)))

def part478 : Plan := (.ask 3 21 (.ask 4 21 (.ask 7 22 (.ask 8 22 (.leaf 2149) (.leaf 2148)) (.leaf 2147)) (.ask 7 22 (.ask 8 22 (.leaf 2126) (.leaf 2125)) (.leaf 2124))) (.ask 7 22 (.ask 8 22 (.leaf 2103) (.leaf 2102)) (.leaf 2101)))

def part479 : Plan := (.ask 4 21 (.ask 5 22 (.leaf 2146) (.ask 21 22 (.leaf 2145) (.leaf 2144))) (.ask 3 21 (.ask 5 22 (.leaf 2123) (.leaf 2122)) (.ask 5 22 (.leaf 2100) (.leaf 2099))))

def part480 : Plan := (.ask 0 21 (.ask 1 21 (.ask 7 22 (.ask 8 22 (.leaf 2080) (.leaf 2079)) (.leaf 2078)) (.ask 7 22 (.ask 8 22 (.leaf 2057) (.leaf 2056)) (.leaf 2055))) (.ask 7 22 (.ask 8 22 (.leaf 2034) (.leaf 2033)) (.leaf 2032)))

def part481 : Plan := (.ask 5 22 (.ask 0 21 (.ask 1 21 (.leaf 2077) (.leaf 2054)) (.leaf 2031)) (.ask 0 21 (.ask 1 21 (.leaf 2076) (.leaf 2053)) (.leaf 2030)))

def part482 : Plan := (.ask 5 21 (.ask 7 21 (.ask 7 22 part474 part475) (.ask 6 21 part476 part477)) (.ask 2 21 (.ask 6 22 part478 part479) (.ask 6 22 part480 part481)))

def part483 : Plan := (.ask 8 21 (.ask 21 22 (.ask 20 22 (.leaf 1736) (.leaf 1735)) (.ask 8 22 (.leaf 1734) (.leaf 1733))) (.ask 8 22 (.ask 20 22 (.leaf 1713) (.leaf 1712)) (.ask 21 22 (.leaf 1711) (.leaf 1710))))

def part484 : Plan := (.ask 5 21 (.ask 6 21 (.ask 8 22 (.ask 20 22 (.leaf 1690) (.leaf 1689)) (.leaf 1688)) (.ask 8 22 (.ask 20 22 (.leaf 1667) (.leaf 1666)) (.leaf 1665))) (.ask 8 22 (.ask 20 22 (.leaf 1644) (.leaf 1643)) (.leaf 1642)))

def part485 : Plan := (.ask 2 21 (.ask 3 21 (.ask 8 22 (.ask 20 22 (.leaf 1621) (.leaf 1620)) (.leaf 1619)) (.ask 8 22 (.ask 20 22 (.leaf 1598) (.leaf 1597)) (.leaf 1596))) (.ask 8 22 (.ask 20 22 (.leaf 1575) (.leaf 1574)) (.leaf 1573)))

def part486 : Plan := (.ask 0 21 (.ask 8 22 (.ask 20 22 (.leaf 1552) (.leaf 1551)) (.leaf 1550)) (.ask 8 22 (.ask 20 22 (.leaf 1529) (.leaf 1528)) (.leaf 1527)))

def part487 : Plan := (.ask 6 22 (.ask 7 21 (.ask 8 21 (.leaf 1732) (.leaf 1709)) (.ask 21 22 (.leaf 1687) (.leaf 1686))) (.ask 5 22 (.ask 7 21 (.ask 8 21 (.leaf 1731) (.leaf 1708)) (.leaf 1685)) (.ask 7 21 (.ask 8 21 (.leaf 1730) (.leaf 1707)) (.leaf 1684))))

def part488 : Plan := (.ask 5 21 (.ask 21 22 (.ask 6 22 (.leaf 1664) (.leaf 1663)) (.ask 5 22 (.leaf 1662) (.leaf 1661))) (.ask 5 22 (.ask 6 22 (.leaf 1641) (.leaf 1640)) (.ask 21 22 (.leaf 1639) (.leaf 1638))))

def part489 : Plan := (.ask 2 21 (.ask 3 21 (.ask 5 22 (.ask 6 22 (.leaf 1618) (.leaf 1617)) (.leaf 1616)) (.ask 5 22 (.ask 6 22 (.leaf 1595) (.leaf 1594)) (.leaf 1593))) (.ask 5 22 (.ask 6 22 (.leaf 1572) (.leaf 1571)) (.leaf 1570)))

def part490 : Plan := (.ask 0 21 (.ask 5 22 (.ask 6 22 (.leaf 1549) (.leaf 1548)) (.leaf 1547)) (.ask 5 22 (.ask 6 22 (.leaf 1526) (.leaf 1525)) (.leaf 1524)))

def part491 : Plan := (.ask 7 22 (.ask 4 21 (.ask 7 21 part483 part484) (.ask 1 21 part485 part486)) (.ask 4 21 (.ask 6 21 part487 part488) (.ask 1 21 part489 part490)))

def part492 : Plan := (.ask 7 20 (.ask 7 21 (.ask 8 22 (.leaf 1207) (.ask 20 22 (.leaf 1206) (.leaf 1205))) (.ask 20 22 (.ask 8 22 (.leaf 1184) (.leaf 1183)) (.ask 7 22 (.leaf 1182) (.leaf 1181)))) (.ask 7 22 (.ask 8 22 (.leaf 678) (.leaf 677)) (.ask 20 22 (.leaf 676) (.leaf 675))))

def part493 : Plan := (.ask 6 22 (.ask 7 21 (.ask 7 22 (.leaf 1204) (.leaf 1203)) (.ask 7 20 (.leaf 1180) (.leaf 674))) (.ask 5 22 (.ask 7 20 (.ask 7 21 (.leaf 1202) (.leaf 1179)) (.leaf 673)) (.ask 7 20 (.ask 7 21 (.leaf 1201) (.leaf 1178)) (.leaf 672))))

def part494 : Plan := (.ask 7 20 (.ask 20 22 (.ask 8 22 (.leaf 1161) (.leaf 1160)) (.ask 7 22 (.leaf 1159) (.leaf 1158))) (.ask 6 20 (.ask 7 22 (.ask 8 22 (.leaf 655) (.leaf 654)) (.ask 20 22 (.leaf 653) (.leaf 652))) (.ask 7 22 (.ask 8 22 (.leaf 149) (.leaf 148)) (.leaf 147))))

def part495 : Plan := (.ask 6 20 (.ask 7 20 (.ask 5 22 (.ask 21 22 (.leaf 1157) (.leaf 1156)) (.leaf 1155)) (.ask 5 22 (.ask 21 22 (.leaf 651) (.leaf 650)) (.leaf 649))) (.ask 21 22 (.ask 20 22 (.leaf 146) (.leaf 145)) (.ask 5 22 (.leaf 144) (.leaf 143))))

def part496 : Plan := (.ask 7 20 (.ask 20 22 (.ask 8 22 (.leaf 1138) (.leaf 1137)) (.ask 7 22 (.leaf 1136) (.leaf 1135))) (.ask 6 20 (.ask 7 22 (.ask 8 22 (.leaf 632) (.leaf 631)) (.ask 20 22 (.leaf 630) (.leaf 629))) (.ask 7 22 (.ask 8 22 (.leaf 126) (.leaf 125)) (.leaf 124))))

def part497 : Plan := (.ask 5 22 (.ask 6 20 (.ask 7 20 (.leaf 1134) (.leaf 628)) (.ask 20 22 (.leaf 123) (.leaf 122))) (.ask 21 22 (.ask 6 20 (.ask 7 20 (.leaf 1133) (.leaf 627)) (.leaf 121)) (.ask 6 20 (.ask 7 20 (.leaf 1132) (.leaf 626)) (.leaf 120))))

def part498 : Plan := (.ask 6 20 (.ask 7 20 (.ask 8 22 (.leaf 1115) (.leaf 1114)) (.ask 7 22 (.ask 8 22 (.leaf 609) (.leaf 608)) (.leaf 607))) (.ask 7 22 (.ask 8 22 (.leaf 103) (.leaf 102)) (.ask 6 22 (.leaf 101) (.leaf 100))))

def part499 : Plan := (.ask 7 20 (.ask 6 22 (.ask 7 22 (.leaf 1113) (.leaf 1112)) (.ask 5 22 (.leaf 1111) (.leaf 1110))) (.ask 5 22 (.ask 6 20 (.ask 6 22 (.leaf 606) (.leaf 605)) (.leaf 99)) (.ask 6 20 (.leaf 604) (.leaf 98))))

def part500 : Plan := (.ask 5 21 (.ask 6 21 (.ask 21 22 part492 part493) (.ask 6 22 part494 part495)) (.ask 4 21 (.ask 6 22 part496 part497) (.ask 20 22 part498 part499)))

def part501 : Plan := (.ask 6 20 (.ask 7 20 (.ask 8 22 (.leaf 1092) (.leaf 1091)) (.ask 7 22 (.ask 8 22 (.leaf 586) (.leaf 585)) (.leaf 584))) (.ask 7 22 (.ask 8 22 (.leaf 80) (.leaf 79)) (.ask 6 22 (.leaf 78) (.leaf 77))))

def part502 : Plan := (.ask 7 20 (.ask 6 22 (.ask 7 22 (.leaf 1090) (.leaf 1089)) (.ask 5 22 (.leaf 1088) (.leaf 1087))) (.ask 5 22 (.ask 6 20 (.ask 6 22 (.leaf 583) (.leaf 582)) (.leaf 76)) (.ask 6 20 (.leaf 581) (.leaf 75))))

def part503 : Plan := (.ask 6 20 (.ask 7 20 (.ask 8 22 (.leaf 1069) (.leaf 1068)) (.ask 7 22 (.ask 8 22 (.leaf 563) (.leaf 562)) (.leaf 561))) (.ask 7 22 (.ask 8 22 (.leaf 57) (.leaf 56)) (.ask 6 22 (.leaf 55) (.leaf 54))))

def part504 : Plan := (.ask 7 20 (.ask 6 22 (.ask 7 22 (.leaf 1067) (.leaf 1066)) (.ask 5 22 (.leaf 1065) (.leaf 1064))) (.ask 5 22 (.ask 6 20 (.ask 6 22 (.leaf 560) (.leaf 559)) (.leaf 53)) (.ask 6 20 (.leaf 558) (.leaf 52))))

def part505 : Plan := (.ask 6 20 (.ask 7 20 (.ask 8 22 (.leaf 1046) (.leaf 1045)) (.ask 7 22 (.ask 8 22 (.leaf 540) (.leaf 539)) (.leaf 538))) (.ask 7 22 (.ask 8 22 (.leaf 34) (.leaf 33)) (.ask 6 22 (.leaf 32) (.leaf 31))))

def part506 : Plan := (.ask 7 20 (.ask 6 22 (.ask 7 22 (.leaf 1044) (.leaf 1043)) (.ask 5 22 (.leaf 1042) (.leaf 1041))) (.ask 5 22 (.ask 6 20 (.ask 6 22 (.leaf 537) (.leaf 536)) (.leaf 30)) (.ask 6 20 (.leaf 535) (.leaf 29))))

def part507 : Plan := (.ask 6 20 (.ask 7 20 (.ask 8 22 (.leaf 1023) (.leaf 1022)) (.ask 7 22 (.ask 8 22 (.leaf 517) (.leaf 516)) (.leaf 515))) (.ask 7 22 (.ask 8 22 (.leaf 11) (.leaf 10)) (.ask 6 22 (.leaf 9) (.leaf 8))))

def part508 : Plan := (.ask 7 20 (.ask 6 22 (.ask 7 22 (.leaf 1021) (.leaf 1020)) (.ask 5 22 (.leaf 1019) (.leaf 1018))) (.ask 5 22 (.ask 6 20 (.ask 6 22 (.leaf 514) (.leaf 513)) (.leaf 7)) (.ask 6 20 (.leaf 512) (.leaf 6))))

def part509 : Plan := (.ask 1 21 (.ask 2 21 (.ask 20 22 part501 part502) (.ask 20 22 part503 part504)) (.ask 0 21 (.ask 20 22 part505 part506) (.ask 20 22 part507 part508)))

def part510 : Plan := (.ask 10 20 (.ask 6 21 (.ask 9 21 part446 part455) (.ask 12 20 part464 part473)) (.ask 8 20 (.ask 9 20 part482 part491) (.ask 3 21 part500 part509)))

def part511 : Plan := (.ask 2 22 (.ask 3 22 (.ask 13 20 (.ask 13 21 (.leaf 4374) (.leaf 4351)) (.leaf 3845)) (.ask 13 20 (.ask 13 21 (.leaf 4373) (.leaf 4350)) (.leaf 3844))) (.ask 13 20 (.ask 13 21 (.leaf 4372) (.leaf 4349)) (.leaf 3843)))

def part512 : Plan := (.ask 0 22 (.ask 13 20 (.ask 13 21 (.leaf 4371) (.leaf 4348)) (.leaf 3842)) (.ask 13 20 (.ask 13 21 (.leaf 4370) (.leaf 4347)) (.leaf 3841)))

def part513 : Plan := (.ask 2 22 (.ask 3 22 (.ask 12 20 (.ask 13 20 (.leaf 4328) (.leaf 3822)) (.leaf 3316)) (.ask 12 20 (.ask 13 20 (.leaf 4327) (.leaf 3821)) (.leaf 3315))) (.ask 12 20 (.ask 13 20 (.leaf 4326) (.leaf 3820)) (.leaf 3314)))

def part514 : Plan := (.ask 0 22 (.ask 12 20 (.ask 13 20 (.leaf 4325) (.leaf 3819)) (.leaf 3313)) (.ask 12 20 (.ask 13 20 (.leaf 4324) (.leaf 3818)) (.leaf 3312)))

def part515 : Plan := (.ask 13 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 4305) (.leaf 4304)) (.leaf 4303)) (.ask 0 22 (.leaf 4302) (.leaf 4301))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3799) (.leaf 3798)) (.leaf 3797)) (.ask 0 22 (.leaf 3796) (.leaf 3795))))

def part516 : Plan := (.ask 11 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3293) (.leaf 3292)) (.leaf 3291)) (.ask 0 22 (.leaf 3290) (.leaf 3289))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2787) (.leaf 2786)) (.leaf 2785)) (.ask 0 22 (.leaf 2784) (.leaf 2783))))

def part517 : Plan := (.ask 13 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 4282) (.leaf 4281)) (.leaf 4280)) (.ask 0 22 (.leaf 4279) (.leaf 4278))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3776) (.leaf 3775)) (.leaf 3774)) (.ask 0 22 (.leaf 3773) (.leaf 3772))))

def part518 : Plan := (.ask 11 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3270) (.leaf 3269)) (.leaf 3268)) (.ask 0 22 (.leaf 3267) (.leaf 3266))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2764) (.leaf 2763)) (.leaf 2762)) (.ask 0 22 (.leaf 2761) (.leaf 2760))))

def part519 : Plan := (.ask 11 21 (.ask 12 21 (.ask 1 22 part511 part512) (.ask 1 22 part513 part514)) (.ask 10 21 (.ask 12 20 part515 part516) (.ask 12 20 part517 part518)))

def part520 : Plan := (.ask 13 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 4259) (.leaf 4258)) (.leaf 4257)) (.ask 0 22 (.leaf 4256) (.leaf 4255))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3753) (.leaf 3752)) (.leaf 3751)) (.ask 0 22 (.leaf 3750) (.leaf 3749))))

def part521 : Plan := (.ask 11 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3247) (.leaf 3246)) (.leaf 3245)) (.ask 0 22 (.leaf 3244) (.leaf 3243))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2741) (.leaf 2740)) (.leaf 2739)) (.ask 0 22 (.leaf 2738) (.leaf 2737))))

def part522 : Plan := (.ask 13 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 4236) (.leaf 4235)) (.leaf 4234)) (.ask 0 22 (.leaf 4233) (.leaf 4232))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3730) (.leaf 3729)) (.leaf 3728)) (.ask 0 22 (.leaf 3727) (.leaf 3726))))

def part523 : Plan := (.ask 11 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3224) (.leaf 3223)) (.leaf 3222)) (.ask 0 22 (.leaf 3221) (.leaf 3220))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2718) (.leaf 2717)) (.leaf 2716)) (.ask 0 22 (.leaf 2715) (.leaf 2714))))

def part524 : Plan := (.ask 13 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 4213) (.leaf 4212)) (.leaf 4211)) (.ask 0 22 (.leaf 4210) (.leaf 4209))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3707) (.leaf 3706)) (.leaf 3705)) (.ask 0 22 (.leaf 3704) (.leaf 3703))))

def part525 : Plan := (.ask 11 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3201) (.leaf 3200)) (.leaf 3199)) (.ask 0 22 (.leaf 3198) (.leaf 3197))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2695) (.leaf 2694)) (.leaf 2693)) (.ask 0 22 (.leaf 2692) (.leaf 2691))))

def part526 : Plan := (.ask 13 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 4190) (.leaf 4189)) (.leaf 4188)) (.ask 0 22 (.leaf 4187) (.leaf 4186))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3684) (.leaf 3683)) (.leaf 3682)) (.ask 0 22 (.leaf 3681) (.leaf 3680))))

def part527 : Plan := (.ask 11 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 3178) (.leaf 3177)) (.leaf 3176)) (.ask 0 22 (.leaf 3175) (.leaf 3174))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2672) (.leaf 2671)) (.leaf 2670)) (.ask 0 22 (.leaf 2669) (.leaf 2668))))

def part528 : Plan := (.ask 7 21 (.ask 8 21 (.ask 12 20 part520 part521) (.ask 12 20 part522 part523)) (.ask 6 21 (.ask 12 20 part524 part525) (.ask 12 20 part526 part527)))

def part529 : Plan := (.ask 3 22 (.ask 21 22 (.ask 3 21 (.leaf 4145) (.leaf 4122)) (.ask 4 21 (.leaf 4167) (.leaf 4144))) (.ask 3 21 (.ask 4 21 (.leaf 4166) (.leaf 4143)) (.ask 21 22 (.leaf 4121) (.leaf 4120))))

def part530 : Plan := (.ask 0 22 (.ask 1 22 (.ask 3 21 (.ask 4 21 (.leaf 4165) (.leaf 4142)) (.leaf 4119)) (.ask 3 21 (.ask 4 21 (.leaf 4164) (.leaf 4141)) (.leaf 4118))) (.ask 3 21 (.ask 4 21 (.leaf 4163) (.leaf 4140)) (.leaf 4117)))

def part531 : Plan := (.ask 1 21 (.ask 2 22 (.ask 3 22 (.leaf 4099) (.leaf 4098)) (.ask 21 22 (.leaf 4097) (.leaf 4096))) (.ask 0 21 (.ask 2 22 (.ask 3 22 (.leaf 4076) (.leaf 4075)) (.leaf 4074)) (.ask 2 22 (.ask 3 22 (.leaf 4053) (.leaf 4052)) (.leaf 4051))))

def part532 : Plan := (.ask 0 22 (.ask 21 22 (.ask 0 21 (.leaf 4073) (.leaf 4050)) (.ask 1 21 (.leaf 4095) (.leaf 4072))) (.ask 0 21 (.ask 1 21 (.leaf 4094) (.leaf 4071)) (.ask 21 22 (.leaf 4049) (.leaf 4048))))

def part533 : Plan := (.ask 3 22 (.ask 21 22 (.ask 3 21 (.leaf 3639) (.leaf 3616)) (.ask 4 21 (.leaf 3661) (.leaf 3638))) (.ask 3 21 (.ask 4 21 (.leaf 3660) (.leaf 3637)) (.ask 21 22 (.leaf 3615) (.leaf 3614))))

def part534 : Plan := (.ask 0 22 (.ask 1 22 (.ask 3 21 (.ask 4 21 (.leaf 3659) (.leaf 3636)) (.leaf 3613)) (.ask 3 21 (.ask 4 21 (.leaf 3658) (.leaf 3635)) (.leaf 3612))) (.ask 3 21 (.ask 4 21 (.leaf 3657) (.leaf 3634)) (.leaf 3611)))

def part535 : Plan := (.ask 1 21 (.ask 2 22 (.ask 3 22 (.leaf 3593) (.leaf 3592)) (.ask 21 22 (.leaf 3591) (.leaf 3590))) (.ask 0 21 (.ask 2 22 (.ask 3 22 (.leaf 3570) (.leaf 3569)) (.leaf 3568)) (.ask 2 22 (.ask 3 22 (.leaf 3547) (.leaf 3546)) (.leaf 3545))))

def part536 : Plan := (.ask 0 22 (.ask 21 22 (.ask 0 21 (.leaf 3567) (.leaf 3544)) (.ask 1 21 (.leaf 3589) (.leaf 3566))) (.ask 0 21 (.ask 1 21 (.leaf 3588) (.leaf 3565)) (.ask 21 22 (.leaf 3543) (.leaf 3542))))

def part537 : Plan := (.ask 13 20 (.ask 2 21 (.ask 2 22 part529 part530) (.ask 1 22 part531 part532)) (.ask 2 21 (.ask 2 22 part533 part534) (.ask 1 22 part535 part536)))

def part538 : Plan := (.ask 3 22 (.ask 21 22 (.ask 3 21 (.leaf 3133) (.leaf 3110)) (.ask 4 21 (.leaf 3155) (.leaf 3132))) (.ask 3 21 (.ask 4 21 (.leaf 3154) (.leaf 3131)) (.ask 21 22 (.leaf 3109) (.leaf 3108))))

def part539 : Plan := (.ask 0 22 (.ask 1 22 (.ask 3 21 (.ask 4 21 (.leaf 3153) (.leaf 3130)) (.leaf 3107)) (.ask 3 21 (.ask 4 21 (.leaf 3152) (.leaf 3129)) (.leaf 3106))) (.ask 3 21 (.ask 4 21 (.leaf 3151) (.leaf 3128)) (.leaf 3105)))

def part540 : Plan := (.ask 1 21 (.ask 2 22 (.ask 3 22 (.leaf 3087) (.leaf 3086)) (.ask 21 22 (.leaf 3085) (.leaf 3084))) (.ask 0 21 (.ask 2 22 (.ask 3 22 (.leaf 3064) (.leaf 3063)) (.leaf 3062)) (.ask 2 22 (.ask 3 22 (.leaf 3041) (.leaf 3040)) (.leaf 3039))))

def part541 : Plan := (.ask 0 22 (.ask 21 22 (.ask 0 21 (.leaf 3061) (.leaf 3038)) (.ask 1 21 (.leaf 3083) (.leaf 3060))) (.ask 0 21 (.ask 1 21 (.leaf 3082) (.leaf 3059)) (.ask 21 22 (.leaf 3037) (.leaf 3036))))

def part542 : Plan := (.ask 3 22 (.ask 21 22 (.ask 3 21 (.leaf 2627) (.leaf 2604)) (.ask 4 21 (.leaf 2649) (.leaf 2626))) (.ask 3 21 (.ask 4 21 (.leaf 2648) (.leaf 2625)) (.ask 21 22 (.leaf 2603) (.leaf 2602))))

def part543 : Plan := (.ask 0 22 (.ask 1 22 (.ask 3 21 (.ask 4 21 (.leaf 2647) (.leaf 2624)) (.leaf 2601)) (.ask 3 21 (.ask 4 21 (.leaf 2646) (.leaf 2623)) (.leaf 2600))) (.ask 3 21 (.ask 4 21 (.leaf 2645) (.leaf 2622)) (.leaf 2599)))

def part544 : Plan := (.ask 1 21 (.ask 2 22 (.ask 3 22 (.leaf 2581) (.leaf 2580)) (.ask 21 22 (.leaf 2579) (.leaf 2578))) (.ask 0 21 (.ask 2 22 (.ask 3 22 (.leaf 2558) (.leaf 2557)) (.leaf 2556)) (.ask 2 22 (.ask 3 22 (.leaf 2535) (.leaf 2534)) (.leaf 2533))))

def part545 : Plan := (.ask 0 22 (.ask 21 22 (.ask 0 21 (.leaf 2555) (.leaf 2532)) (.ask 1 21 (.leaf 2577) (.leaf 2554))) (.ask 0 21 (.ask 1 21 (.leaf 2576) (.leaf 2553)) (.ask 21 22 (.leaf 2531) (.leaf 2530))))

def part546 : Plan := (.ask 11 20 (.ask 2 21 (.ask 2 22 part538 part539) (.ask 1 22 part540 part541)) (.ask 2 21 (.ask 2 22 part542 part543) (.ask 1 22 part544 part545)))

def part547 : Plan := (.ask 2 22 (.ask 3 22 (.ask 9 20 (.ask 9 21 (.leaf 2258) (.leaf 2235)) (.leaf 1729)) (.ask 9 20 (.ask 9 21 (.leaf 2257) (.leaf 2234)) (.leaf 1728))) (.ask 9 20 (.ask 9 21 (.leaf 2256) (.leaf 2233)) (.leaf 1727)))

def part548 : Plan := (.ask 0 22 (.ask 9 20 (.ask 9 21 (.leaf 2255) (.leaf 2232)) (.leaf 1726)) (.ask 9 20 (.ask 9 21 (.leaf 2254) (.leaf 2231)) (.leaf 1725)))

def part549 : Plan := (.ask 9 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2212) (.leaf 2211)) (.leaf 2210)) (.ask 0 22 (.leaf 2209) (.leaf 2208))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 1706) (.leaf 1705)) (.leaf 1704)) (.ask 0 22 (.leaf 1703) (.leaf 1702))))

def part550 : Plan := (.ask 9 20 (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 2189) (.leaf 2188)) (.leaf 2187)) (.ask 0 22 (.leaf 2186) (.leaf 2185))) (.ask 1 22 (.ask 2 22 (.ask 3 22 (.leaf 1683) (.leaf 1682)) (.leaf 1681)) (.ask 0 22 (.leaf 1680) (.leaf 1679))))

def part551 : Plan := (.ask 3 22 (.ask 4 21 (.ask 5 21 (.leaf 2166) (.leaf 2143)) (.ask 21 22 (.leaf 2121) (.leaf 2120))) (.ask 4 21 (.ask 5 21 (.leaf 2165) (.leaf 2142)) (.leaf 2119)))

def part552 : Plan := (.ask 0 22 (.ask 1 22 (.ask 4 21 (.ask 5 21 (.leaf 2164) (.leaf 2141)) (.leaf 2118)) (.ask 4 21 (.ask 5 21 (.leaf 2163) (.leaf 2140)) (.leaf 2117))) (.ask 4 21 (.ask 5 21 (.leaf 2162) (.leaf 2139)) (.leaf 2116)))

def part553 : Plan := (.ask 3 22 (.ask 4 21 (.ask 5 21 (.leaf 1660) (.leaf 1637)) (.ask 21 22 (.leaf 1615) (.leaf 1614))) (.ask 4 21 (.ask 5 21 (.leaf 1659) (.leaf 1636)) (.leaf 1613)))

def part554 : Plan := (.ask 0 22 (.ask 1 22 (.ask 4 21 (.ask 5 21 (.leaf 1658) (.leaf 1635)) (.leaf 1612)) (.ask 4 21 (.ask 5 21 (.leaf 1657) (.leaf 1634)) (.leaf 1611))) (.ask 4 21 (.ask 5 21 (.leaf 1656) (.leaf 1633)) (.leaf 1610)))

def part555 : Plan := (.ask 6 21 (.ask 8 21 (.ask 1 22 part547 part548) (.ask 7 21 part549 part550)) (.ask 9 20 (.ask 2 22 part551 part552) (.ask 2 22 part553 part554)))

def part556 : Plan := (.ask 2 22 (.ask 3 22 (.ask 7 20 (.ask 7 21 (.leaf 1200) (.leaf 1177)) (.leaf 671)) (.ask 7 20 (.ask 7 21 (.leaf 1199) (.leaf 1176)) (.leaf 670))) (.ask 7 20 (.ask 7 21 (.leaf 1198) (.leaf 1175)) (.leaf 669)))

def part557 : Plan := (.ask 0 22 (.ask 7 20 (.ask 7 21 (.leaf 1197) (.leaf 1174)) (.leaf 668)) (.ask 7 20 (.ask 7 21 (.leaf 1196) (.leaf 1173)) (.leaf 667)))

def part558 : Plan := (.ask 2 22 (.ask 3 22 (.ask 6 20 (.ask 7 20 (.leaf 1154) (.leaf 648)) (.leaf 142)) (.ask 6 20 (.ask 7 20 (.leaf 1153) (.leaf 647)) (.leaf 141))) (.ask 6 20 (.ask 7 20 (.leaf 1152) (.leaf 646)) (.leaf 140)))

def part559 : Plan := (.ask 0 22 (.ask 6 20 (.ask 7 20 (.leaf 1151) (.leaf 645)) (.leaf 139)) (.ask 6 20 (.ask 7 20 (.leaf 1150) (.leaf 644)) (.leaf 138)))

def part560 : Plan := (.ask 4 21 (.ask 6 20 (.ask 7 20 (.leaf 1131) (.leaf 625)) (.leaf 119)) (.ask 21 22 (.ask 6 20 (.ask 7 20 (.leaf 1109) (.leaf 603)) (.leaf 97)) (.ask 6 20 (.ask 7 20 (.leaf 1108) (.leaf 602)) (.leaf 96))))

def part561 : Plan := (.ask 4 21 (.ask 6 20 (.ask 7 20 (.leaf 1130) (.leaf 624)) (.leaf 118)) (.ask 6 20 (.ask 7 20 (.leaf 1107) (.leaf 601)) (.leaf 95)))

def part562 : Plan := (.ask 0 22 (.ask 1 22 (.ask 6 20 (.ask 7 20 (.leaf 1129) (.leaf 623)) (.leaf 117)) (.ask 6 20 (.ask 7 20 (.leaf 1128) (.leaf 622)) (.leaf 116))) (.ask 6 20 (.ask 7 20 (.leaf 1127) (.leaf 621)) (.leaf 115)))

def part563 : Plan := (.ask 0 22 (.ask 1 22 (.ask 6 20 (.ask 7 20 (.leaf 1106) (.leaf 600)) (.leaf 94)) (.ask 6 20 (.ask 7 20 (.leaf 1105) (.leaf 599)) (.leaf 93))) (.ask 6 20 (.ask 7 20 (.leaf 1104) (.leaf 598)) (.leaf 92)))

def part564 : Plan := (.ask 5 21 (.ask 6 21 (.ask 1 22 part556 part557) (.ask 1 22 part558 part559)) (.ask 2 22 (.ask 3 22 part560 part561) (.ask 4 21 part562 part563)))

def part565 : Plan := (.ask 3 22 (.ask 8 20 (.ask 9 20 (.leaf 2098) (.leaf 1592)) (.leaf 1086)) (.ask 21 22 (.ask 8 20 (.ask 9 20 (.leaf 2097) (.leaf 1591)) (.leaf 1085)) (.ask 8 20 (.ask 9 20 (.leaf 2096) (.leaf 1590)) (.leaf 1084))))

def part566 : Plan := (.ask 6 20 (.ask 3 22 (.leaf 580) (.ask 21 22 (.leaf 579) (.leaf 578))) (.ask 3 22 (.leaf 74) (.ask 21 22 (.leaf 73) (.leaf 72))))

def part567 : Plan := (.ask 0 22 (.ask 1 22 (.ask 8 20 (.ask 9 20 (.leaf 2095) (.leaf 1589)) (.leaf 1083)) (.ask 8 20 (.ask 9 20 (.leaf 2094) (.leaf 1588)) (.leaf 1082))) (.ask 8 20 (.ask 9 20 (.leaf 2093) (.leaf 1587)) (.leaf 1081)))

def part568 : Plan := (.ask 6 20 (.ask 0 22 (.ask 1 22 (.leaf 577) (.leaf 576)) (.leaf 575)) (.ask 0 22 (.ask 1 22 (.leaf 71) (.leaf 70)) (.leaf 69)))

def part569 : Plan := (.ask 2 22 (.ask 3 22 (.ask 8 20 (.ask 9 20 (.leaf 2075) (.leaf 1569)) (.leaf 1063)) (.ask 8 20 (.ask 9 20 (.leaf 2074) (.leaf 1568)) (.leaf 1062))) (.ask 8 20 (.ask 9 20 (.leaf 2073) (.leaf 1567)) (.leaf 1061)))

def part570 : Plan := (.ask 6 20 (.ask 2 22 (.ask 3 22 (.leaf 557) (.leaf 556)) (.leaf 555)) (.ask 2 22 (.ask 3 22 (.leaf 51) (.leaf 50)) (.leaf 49)))

def part571 : Plan := (.ask 0 22 (.ask 1 22 (.ask 8 20 (.ask 9 20 (.leaf 2072) (.leaf 1566)) (.leaf 1060)) (.ask 8 20 (.ask 9 20 (.leaf 2071) (.leaf 1565)) (.leaf 1059))) (.ask 8 20 (.ask 9 20 (.leaf 2070) (.leaf 1564)) (.leaf 1058)))

def part572 : Plan := (.ask 6 20 (.ask 0 22 (.ask 1 22 (.leaf 554) (.leaf 553)) (.leaf 552)) (.ask 0 22 (.ask 1 22 (.leaf 48) (.leaf 47)) (.leaf 46)))

def part573 : Plan := (.ask 2 21 (.ask 2 22 (.ask 7 20 part565 part566) (.ask 7 20 part567 part568)) (.ask 21 22 (.ask 7 20 part569 part570) (.ask 7 20 part571 part572)))

def part574 : Plan := (.ask 2 22 (.ask 3 22 (.ask 8 20 (.ask 9 20 (.leaf 2052) (.leaf 1546)) (.leaf 1040)) (.ask 8 20 (.ask 9 20 (.leaf 2051) (.leaf 1545)) (.leaf 1039))) (.ask 8 20 (.ask 9 20 (.leaf 2050) (.leaf 1544)) (.leaf 1038)))

def part575 : Plan := (.ask 6 20 (.ask 2 22 (.ask 3 22 (.leaf 534) (.leaf 533)) (.leaf 532)) (.ask 2 22 (.ask 3 22 (.leaf 28) (.leaf 27)) (.leaf 26)))

def part576 : Plan := (.ask 0 22 (.ask 21 22 (.ask 8 20 (.ask 9 20 (.leaf 2049) (.leaf 1543)) (.leaf 1037)) (.ask 8 20 (.ask 9 20 (.leaf 2048) (.leaf 1542)) (.leaf 1036))) (.ask 8 20 (.ask 9 20 (.leaf 2047) (.leaf 1541)) (.leaf 1035)))

def part577 : Plan := (.ask 6 20 (.ask 0 22 (.ask 21 22 (.leaf 531) (.leaf 530)) (.leaf 529)) (.ask 0 22 (.ask 21 22 (.leaf 25) (.leaf 24)) (.leaf 23)))

def part578 : Plan := (.ask 2 22 (.ask 3 22 (.ask 8 20 (.ask 9 20 (.leaf 2029) (.leaf 1523)) (.leaf 1017)) (.ask 8 20 (.ask 9 20 (.leaf 2028) (.leaf 1522)) (.leaf 1016))) (.ask 8 20 (.ask 9 20 (.leaf 2027) (.leaf 1521)) (.leaf 1015)))

def part579 : Plan := (.ask 6 20 (.ask 2 22 (.ask 3 22 (.leaf 511) (.leaf 510)) (.leaf 509)) (.ask 2 22 (.ask 3 22 (.leaf 5) (.leaf 4)) (.leaf 3)))

def part580 : Plan := (.ask 0 22 (.ask 8 20 (.ask 9 20 (.leaf 2026) (.leaf 1520)) (.leaf 1014)) (.ask 21 22 (.ask 8 20 (.ask 9 20 (.leaf 2025) (.leaf 1519)) (.leaf 1013)) (.ask 8 20 (.ask 9 20 (.leaf 2024) (.leaf 1518)) (.leaf 1012))))

def part581 : Plan := (.ask 6 20 (.ask 0 22 (.leaf 508) (.ask 21 22 (.leaf 507) (.leaf 506))) (.ask 0 22 (.leaf 2) (.ask 21 22 (.leaf 1) (.leaf 0))))

def part582 : Plan := (.ask 0 21 (.ask 1 22 (.ask 7 20 part574 part575) (.ask 7 20 part576 part577)) (.ask 1 22 (.ask 7 20 part578 part579) (.ask 7 20 part580 part581)))

def part583 : Plan := (.ask 10 20 (.ask 5 21 (.ask 9 21 part519 part528) (.ask 12 20 part537 part546)) (.ask 3 21 (.ask 8 20 part555 part564) (.ask 1 21 part573 part582)))

def strategy : Plan := (.ask 20 21 (.ask 10 22 (.ask 15 22 part72 part145) (.ask 5 22 part218 part291)) (.ask 9 22 (.ask 14 22 part364 part437) (.ask 4 22 part510 part583)))


theorem depth_verified : height strategy = 13 := by decide

def rightAnswer (g : Fin 9) (u : Fin 22) (v : Fin 23) : Prop :=
  run (observes (word g u v)) strategy = code g u v

instance (g : Fin 9) (u : Fin 22) (v : Fin 23) : Decidable (rightAnswer g u v) :=
  inferInstanceAs (Decidable (run (observes (word g u v)) strategy = code g u v))

theorem row_0_0 : ∀ v : Fin 23, rightAnswer 0 0 v := by decide

theorem row_0_1 : ∀ v : Fin 23, rightAnswer 0 1 v := by decide

theorem row_0_2 : ∀ v : Fin 23, rightAnswer 0 2 v := by decide

theorem row_0_3 : ∀ v : Fin 23, rightAnswer 0 3 v := by decide

theorem row_0_4 : ∀ v : Fin 23, rightAnswer 0 4 v := by decide

theorem row_0_5 : ∀ v : Fin 23, rightAnswer 0 5 v := by decide

theorem row_0_6 : ∀ v : Fin 23, rightAnswer 0 6 v := by decide

theorem row_0_7 : ∀ v : Fin 23, rightAnswer 0 7 v := by decide

theorem row_0_8 : ∀ v : Fin 23, rightAnswer 0 8 v := by decide

theorem row_0_9 : ∀ v : Fin 23, rightAnswer 0 9 v := by decide

theorem row_0_10 : ∀ v : Fin 23, rightAnswer 0 10 v := by decide

theorem row_0_11 : ∀ v : Fin 23, rightAnswer 0 11 v := by decide

theorem row_0_12 : ∀ v : Fin 23, rightAnswer 0 12 v := by decide

theorem row_0_13 : ∀ v : Fin 23, rightAnswer 0 13 v := by decide

theorem row_0_14 : ∀ v : Fin 23, rightAnswer 0 14 v := by decide

theorem row_0_15 : ∀ v : Fin 23, rightAnswer 0 15 v := by decide

theorem row_0_16 : ∀ v : Fin 23, rightAnswer 0 16 v := by decide

theorem row_0_17 : ∀ v : Fin 23, rightAnswer 0 17 v := by decide

theorem row_0_18 : ∀ v : Fin 23, rightAnswer 0 18 v := by decide

theorem row_0_19 : ∀ v : Fin 23, rightAnswer 0 19 v := by decide

theorem row_0_20 : ∀ v : Fin 23, rightAnswer 0 20 v := by decide

theorem row_0_21 : ∀ v : Fin 23, rightAnswer 0 21 v := by decide

theorem group_0 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 0 u v :=
  match u with
  | 0 => row_0_0
  | 1 => row_0_1
  | 2 => row_0_2
  | 3 => row_0_3
  | 4 => row_0_4
  | 5 => row_0_5
  | 6 => row_0_6
  | 7 => row_0_7
  | 8 => row_0_8
  | 9 => row_0_9
  | 10 => row_0_10
  | 11 => row_0_11
  | 12 => row_0_12
  | 13 => row_0_13
  | 14 => row_0_14
  | 15 => row_0_15
  | 16 => row_0_16
  | 17 => row_0_17
  | 18 => row_0_18
  | 19 => row_0_19
  | 20 => row_0_20
  | 21 => row_0_21
  | ⟨n+22,h⟩ => by omega

theorem row_1_0 : ∀ v : Fin 23, rightAnswer 1 0 v := by decide

theorem row_1_1 : ∀ v : Fin 23, rightAnswer 1 1 v := by decide

theorem row_1_2 : ∀ v : Fin 23, rightAnswer 1 2 v := by decide

theorem row_1_3 : ∀ v : Fin 23, rightAnswer 1 3 v := by decide

theorem row_1_4 : ∀ v : Fin 23, rightAnswer 1 4 v := by decide

theorem row_1_5 : ∀ v : Fin 23, rightAnswer 1 5 v := by decide

theorem row_1_6 : ∀ v : Fin 23, rightAnswer 1 6 v := by decide

theorem row_1_7 : ∀ v : Fin 23, rightAnswer 1 7 v := by decide

theorem row_1_8 : ∀ v : Fin 23, rightAnswer 1 8 v := by decide

theorem row_1_9 : ∀ v : Fin 23, rightAnswer 1 9 v := by decide

theorem row_1_10 : ∀ v : Fin 23, rightAnswer 1 10 v := by decide

theorem row_1_11 : ∀ v : Fin 23, rightAnswer 1 11 v := by decide

theorem row_1_12 : ∀ v : Fin 23, rightAnswer 1 12 v := by decide

theorem row_1_13 : ∀ v : Fin 23, rightAnswer 1 13 v := by decide

theorem row_1_14 : ∀ v : Fin 23, rightAnswer 1 14 v := by decide

theorem row_1_15 : ∀ v : Fin 23, rightAnswer 1 15 v := by decide

theorem row_1_16 : ∀ v : Fin 23, rightAnswer 1 16 v := by decide

theorem row_1_17 : ∀ v : Fin 23, rightAnswer 1 17 v := by decide

theorem row_1_18 : ∀ v : Fin 23, rightAnswer 1 18 v := by decide

theorem row_1_19 : ∀ v : Fin 23, rightAnswer 1 19 v := by decide

theorem row_1_20 : ∀ v : Fin 23, rightAnswer 1 20 v := by decide

theorem row_1_21 : ∀ v : Fin 23, rightAnswer 1 21 v := by decide

theorem group_1 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 1 u v :=
  match u with
  | 0 => row_1_0
  | 1 => row_1_1
  | 2 => row_1_2
  | 3 => row_1_3
  | 4 => row_1_4
  | 5 => row_1_5
  | 6 => row_1_6
  | 7 => row_1_7
  | 8 => row_1_8
  | 9 => row_1_9
  | 10 => row_1_10
  | 11 => row_1_11
  | 12 => row_1_12
  | 13 => row_1_13
  | 14 => row_1_14
  | 15 => row_1_15
  | 16 => row_1_16
  | 17 => row_1_17
  | 18 => row_1_18
  | 19 => row_1_19
  | 20 => row_1_20
  | 21 => row_1_21
  | ⟨n+22,h⟩ => by omega

theorem row_2_0 : ∀ v : Fin 23, rightAnswer 2 0 v := by decide

theorem row_2_1 : ∀ v : Fin 23, rightAnswer 2 1 v := by decide

theorem row_2_2 : ∀ v : Fin 23, rightAnswer 2 2 v := by decide

theorem row_2_3 : ∀ v : Fin 23, rightAnswer 2 3 v := by decide

theorem row_2_4 : ∀ v : Fin 23, rightAnswer 2 4 v := by decide

theorem row_2_5 : ∀ v : Fin 23, rightAnswer 2 5 v := by decide

theorem row_2_6 : ∀ v : Fin 23, rightAnswer 2 6 v := by decide

theorem row_2_7 : ∀ v : Fin 23, rightAnswer 2 7 v := by decide

theorem row_2_8 : ∀ v : Fin 23, rightAnswer 2 8 v := by decide

theorem row_2_9 : ∀ v : Fin 23, rightAnswer 2 9 v := by decide

theorem row_2_10 : ∀ v : Fin 23, rightAnswer 2 10 v := by decide

theorem row_2_11 : ∀ v : Fin 23, rightAnswer 2 11 v := by decide

theorem row_2_12 : ∀ v : Fin 23, rightAnswer 2 12 v := by decide

theorem row_2_13 : ∀ v : Fin 23, rightAnswer 2 13 v := by decide

theorem row_2_14 : ∀ v : Fin 23, rightAnswer 2 14 v := by decide

theorem row_2_15 : ∀ v : Fin 23, rightAnswer 2 15 v := by decide

theorem row_2_16 : ∀ v : Fin 23, rightAnswer 2 16 v := by decide

theorem row_2_17 : ∀ v : Fin 23, rightAnswer 2 17 v := by decide

theorem row_2_18 : ∀ v : Fin 23, rightAnswer 2 18 v := by decide

theorem row_2_19 : ∀ v : Fin 23, rightAnswer 2 19 v := by decide

theorem row_2_20 : ∀ v : Fin 23, rightAnswer 2 20 v := by decide

theorem row_2_21 : ∀ v : Fin 23, rightAnswer 2 21 v := by decide

theorem group_2 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 2 u v :=
  match u with
  | 0 => row_2_0
  | 1 => row_2_1
  | 2 => row_2_2
  | 3 => row_2_3
  | 4 => row_2_4
  | 5 => row_2_5
  | 6 => row_2_6
  | 7 => row_2_7
  | 8 => row_2_8
  | 9 => row_2_9
  | 10 => row_2_10
  | 11 => row_2_11
  | 12 => row_2_12
  | 13 => row_2_13
  | 14 => row_2_14
  | 15 => row_2_15
  | 16 => row_2_16
  | 17 => row_2_17
  | 18 => row_2_18
  | 19 => row_2_19
  | 20 => row_2_20
  | 21 => row_2_21
  | ⟨n+22,h⟩ => by omega

theorem row_3_0 : ∀ v : Fin 23, rightAnswer 3 0 v := by decide

theorem row_3_1 : ∀ v : Fin 23, rightAnswer 3 1 v := by decide

theorem row_3_2 : ∀ v : Fin 23, rightAnswer 3 2 v := by decide

theorem row_3_3 : ∀ v : Fin 23, rightAnswer 3 3 v := by decide

theorem row_3_4 : ∀ v : Fin 23, rightAnswer 3 4 v := by decide

theorem row_3_5 : ∀ v : Fin 23, rightAnswer 3 5 v := by decide

theorem row_3_6 : ∀ v : Fin 23, rightAnswer 3 6 v := by decide

theorem row_3_7 : ∀ v : Fin 23, rightAnswer 3 7 v := by decide

theorem row_3_8 : ∀ v : Fin 23, rightAnswer 3 8 v := by decide

theorem row_3_9 : ∀ v : Fin 23, rightAnswer 3 9 v := by decide

theorem row_3_10 : ∀ v : Fin 23, rightAnswer 3 10 v := by decide

theorem row_3_11 : ∀ v : Fin 23, rightAnswer 3 11 v := by decide

theorem row_3_12 : ∀ v : Fin 23, rightAnswer 3 12 v := by decide

theorem row_3_13 : ∀ v : Fin 23, rightAnswer 3 13 v := by decide

theorem row_3_14 : ∀ v : Fin 23, rightAnswer 3 14 v := by decide

theorem row_3_15 : ∀ v : Fin 23, rightAnswer 3 15 v := by decide

theorem row_3_16 : ∀ v : Fin 23, rightAnswer 3 16 v := by decide

theorem row_3_17 : ∀ v : Fin 23, rightAnswer 3 17 v := by decide

theorem row_3_18 : ∀ v : Fin 23, rightAnswer 3 18 v := by decide

theorem row_3_19 : ∀ v : Fin 23, rightAnswer 3 19 v := by decide

theorem row_3_20 : ∀ v : Fin 23, rightAnswer 3 20 v := by decide

theorem row_3_21 : ∀ v : Fin 23, rightAnswer 3 21 v := by decide

theorem group_3 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 3 u v :=
  match u with
  | 0 => row_3_0
  | 1 => row_3_1
  | 2 => row_3_2
  | 3 => row_3_3
  | 4 => row_3_4
  | 5 => row_3_5
  | 6 => row_3_6
  | 7 => row_3_7
  | 8 => row_3_8
  | 9 => row_3_9
  | 10 => row_3_10
  | 11 => row_3_11
  | 12 => row_3_12
  | 13 => row_3_13
  | 14 => row_3_14
  | 15 => row_3_15
  | 16 => row_3_16
  | 17 => row_3_17
  | 18 => row_3_18
  | 19 => row_3_19
  | 20 => row_3_20
  | 21 => row_3_21
  | ⟨n+22,h⟩ => by omega

theorem row_4_0 : ∀ v : Fin 23, rightAnswer 4 0 v := by decide

theorem row_4_1 : ∀ v : Fin 23, rightAnswer 4 1 v := by decide

theorem row_4_2 : ∀ v : Fin 23, rightAnswer 4 2 v := by decide

theorem row_4_3 : ∀ v : Fin 23, rightAnswer 4 3 v := by decide

theorem row_4_4 : ∀ v : Fin 23, rightAnswer 4 4 v := by decide

theorem row_4_5 : ∀ v : Fin 23, rightAnswer 4 5 v := by decide

theorem row_4_6 : ∀ v : Fin 23, rightAnswer 4 6 v := by decide

theorem row_4_7 : ∀ v : Fin 23, rightAnswer 4 7 v := by decide

theorem row_4_8 : ∀ v : Fin 23, rightAnswer 4 8 v := by decide

theorem row_4_9 : ∀ v : Fin 23, rightAnswer 4 9 v := by decide

theorem row_4_10 : ∀ v : Fin 23, rightAnswer 4 10 v := by decide

theorem row_4_11 : ∀ v : Fin 23, rightAnswer 4 11 v := by decide

theorem row_4_12 : ∀ v : Fin 23, rightAnswer 4 12 v := by decide

theorem row_4_13 : ∀ v : Fin 23, rightAnswer 4 13 v := by decide

theorem row_4_14 : ∀ v : Fin 23, rightAnswer 4 14 v := by decide

theorem row_4_15 : ∀ v : Fin 23, rightAnswer 4 15 v := by decide

theorem row_4_16 : ∀ v : Fin 23, rightAnswer 4 16 v := by decide

theorem row_4_17 : ∀ v : Fin 23, rightAnswer 4 17 v := by decide

theorem row_4_18 : ∀ v : Fin 23, rightAnswer 4 18 v := by decide

theorem row_4_19 : ∀ v : Fin 23, rightAnswer 4 19 v := by decide

theorem row_4_20 : ∀ v : Fin 23, rightAnswer 4 20 v := by decide

theorem row_4_21 : ∀ v : Fin 23, rightAnswer 4 21 v := by decide

theorem group_4 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 4 u v :=
  match u with
  | 0 => row_4_0
  | 1 => row_4_1
  | 2 => row_4_2
  | 3 => row_4_3
  | 4 => row_4_4
  | 5 => row_4_5
  | 6 => row_4_6
  | 7 => row_4_7
  | 8 => row_4_8
  | 9 => row_4_9
  | 10 => row_4_10
  | 11 => row_4_11
  | 12 => row_4_12
  | 13 => row_4_13
  | 14 => row_4_14
  | 15 => row_4_15
  | 16 => row_4_16
  | 17 => row_4_17
  | 18 => row_4_18
  | 19 => row_4_19
  | 20 => row_4_20
  | 21 => row_4_21
  | ⟨n+22,h⟩ => by omega

theorem row_5_0 : ∀ v : Fin 23, rightAnswer 5 0 v := by decide

theorem row_5_1 : ∀ v : Fin 23, rightAnswer 5 1 v := by decide

theorem row_5_2 : ∀ v : Fin 23, rightAnswer 5 2 v := by decide

theorem row_5_3 : ∀ v : Fin 23, rightAnswer 5 3 v := by decide

theorem row_5_4 : ∀ v : Fin 23, rightAnswer 5 4 v := by decide

theorem row_5_5 : ∀ v : Fin 23, rightAnswer 5 5 v := by decide

theorem row_5_6 : ∀ v : Fin 23, rightAnswer 5 6 v := by decide

theorem row_5_7 : ∀ v : Fin 23, rightAnswer 5 7 v := by decide

theorem row_5_8 : ∀ v : Fin 23, rightAnswer 5 8 v := by decide

theorem row_5_9 : ∀ v : Fin 23, rightAnswer 5 9 v := by decide

theorem row_5_10 : ∀ v : Fin 23, rightAnswer 5 10 v := by decide

theorem row_5_11 : ∀ v : Fin 23, rightAnswer 5 11 v := by decide

theorem row_5_12 : ∀ v : Fin 23, rightAnswer 5 12 v := by decide

theorem row_5_13 : ∀ v : Fin 23, rightAnswer 5 13 v := by decide

theorem row_5_14 : ∀ v : Fin 23, rightAnswer 5 14 v := by decide

theorem row_5_15 : ∀ v : Fin 23, rightAnswer 5 15 v := by decide

theorem row_5_16 : ∀ v : Fin 23, rightAnswer 5 16 v := by decide

theorem row_5_17 : ∀ v : Fin 23, rightAnswer 5 17 v := by decide

theorem row_5_18 : ∀ v : Fin 23, rightAnswer 5 18 v := by decide

theorem row_5_19 : ∀ v : Fin 23, rightAnswer 5 19 v := by decide

theorem row_5_20 : ∀ v : Fin 23, rightAnswer 5 20 v := by decide

theorem row_5_21 : ∀ v : Fin 23, rightAnswer 5 21 v := by decide

theorem group_5 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 5 u v :=
  match u with
  | 0 => row_5_0
  | 1 => row_5_1
  | 2 => row_5_2
  | 3 => row_5_3
  | 4 => row_5_4
  | 5 => row_5_5
  | 6 => row_5_6
  | 7 => row_5_7
  | 8 => row_5_8
  | 9 => row_5_9
  | 10 => row_5_10
  | 11 => row_5_11
  | 12 => row_5_12
  | 13 => row_5_13
  | 14 => row_5_14
  | 15 => row_5_15
  | 16 => row_5_16
  | 17 => row_5_17
  | 18 => row_5_18
  | 19 => row_5_19
  | 20 => row_5_20
  | 21 => row_5_21
  | ⟨n+22,h⟩ => by omega

theorem row_6_0 : ∀ v : Fin 23, rightAnswer 6 0 v := by decide

theorem row_6_1 : ∀ v : Fin 23, rightAnswer 6 1 v := by decide

theorem row_6_2 : ∀ v : Fin 23, rightAnswer 6 2 v := by decide

theorem row_6_3 : ∀ v : Fin 23, rightAnswer 6 3 v := by decide

theorem row_6_4 : ∀ v : Fin 23, rightAnswer 6 4 v := by decide

theorem row_6_5 : ∀ v : Fin 23, rightAnswer 6 5 v := by decide

theorem row_6_6 : ∀ v : Fin 23, rightAnswer 6 6 v := by decide

theorem row_6_7 : ∀ v : Fin 23, rightAnswer 6 7 v := by decide

theorem row_6_8 : ∀ v : Fin 23, rightAnswer 6 8 v := by decide

theorem row_6_9 : ∀ v : Fin 23, rightAnswer 6 9 v := by decide

theorem row_6_10 : ∀ v : Fin 23, rightAnswer 6 10 v := by decide

theorem row_6_11 : ∀ v : Fin 23, rightAnswer 6 11 v := by decide

theorem row_6_12 : ∀ v : Fin 23, rightAnswer 6 12 v := by decide

theorem row_6_13 : ∀ v : Fin 23, rightAnswer 6 13 v := by decide

theorem row_6_14 : ∀ v : Fin 23, rightAnswer 6 14 v := by decide

theorem row_6_15 : ∀ v : Fin 23, rightAnswer 6 15 v := by decide

theorem row_6_16 : ∀ v : Fin 23, rightAnswer 6 16 v := by decide

theorem row_6_17 : ∀ v : Fin 23, rightAnswer 6 17 v := by decide

theorem row_6_18 : ∀ v : Fin 23, rightAnswer 6 18 v := by decide

theorem row_6_19 : ∀ v : Fin 23, rightAnswer 6 19 v := by decide

theorem row_6_20 : ∀ v : Fin 23, rightAnswer 6 20 v := by decide

theorem row_6_21 : ∀ v : Fin 23, rightAnswer 6 21 v := by decide

theorem group_6 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 6 u v :=
  match u with
  | 0 => row_6_0
  | 1 => row_6_1
  | 2 => row_6_2
  | 3 => row_6_3
  | 4 => row_6_4
  | 5 => row_6_5
  | 6 => row_6_6
  | 7 => row_6_7
  | 8 => row_6_8
  | 9 => row_6_9
  | 10 => row_6_10
  | 11 => row_6_11
  | 12 => row_6_12
  | 13 => row_6_13
  | 14 => row_6_14
  | 15 => row_6_15
  | 16 => row_6_16
  | 17 => row_6_17
  | 18 => row_6_18
  | 19 => row_6_19
  | 20 => row_6_20
  | 21 => row_6_21
  | ⟨n+22,h⟩ => by omega

theorem row_7_0 : ∀ v : Fin 23, rightAnswer 7 0 v := by decide

theorem row_7_1 : ∀ v : Fin 23, rightAnswer 7 1 v := by decide

theorem row_7_2 : ∀ v : Fin 23, rightAnswer 7 2 v := by decide

theorem row_7_3 : ∀ v : Fin 23, rightAnswer 7 3 v := by decide

theorem row_7_4 : ∀ v : Fin 23, rightAnswer 7 4 v := by decide

theorem row_7_5 : ∀ v : Fin 23, rightAnswer 7 5 v := by decide

theorem row_7_6 : ∀ v : Fin 23, rightAnswer 7 6 v := by decide

theorem row_7_7 : ∀ v : Fin 23, rightAnswer 7 7 v := by decide

theorem row_7_8 : ∀ v : Fin 23, rightAnswer 7 8 v := by decide

theorem row_7_9 : ∀ v : Fin 23, rightAnswer 7 9 v := by decide

theorem row_7_10 : ∀ v : Fin 23, rightAnswer 7 10 v := by decide

theorem row_7_11 : ∀ v : Fin 23, rightAnswer 7 11 v := by decide

theorem row_7_12 : ∀ v : Fin 23, rightAnswer 7 12 v := by decide

theorem row_7_13 : ∀ v : Fin 23, rightAnswer 7 13 v := by decide

theorem row_7_14 : ∀ v : Fin 23, rightAnswer 7 14 v := by decide

theorem row_7_15 : ∀ v : Fin 23, rightAnswer 7 15 v := by decide

theorem row_7_16 : ∀ v : Fin 23, rightAnswer 7 16 v := by decide

theorem row_7_17 : ∀ v : Fin 23, rightAnswer 7 17 v := by decide

theorem row_7_18 : ∀ v : Fin 23, rightAnswer 7 18 v := by decide

theorem row_7_19 : ∀ v : Fin 23, rightAnswer 7 19 v := by decide

theorem row_7_20 : ∀ v : Fin 23, rightAnswer 7 20 v := by decide

theorem row_7_21 : ∀ v : Fin 23, rightAnswer 7 21 v := by decide

theorem group_7 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 7 u v :=
  match u with
  | 0 => row_7_0
  | 1 => row_7_1
  | 2 => row_7_2
  | 3 => row_7_3
  | 4 => row_7_4
  | 5 => row_7_5
  | 6 => row_7_6
  | 7 => row_7_7
  | 8 => row_7_8
  | 9 => row_7_9
  | 10 => row_7_10
  | 11 => row_7_11
  | 12 => row_7_12
  | 13 => row_7_13
  | 14 => row_7_14
  | 15 => row_7_15
  | 16 => row_7_16
  | 17 => row_7_17
  | 18 => row_7_18
  | 19 => row_7_19
  | 20 => row_7_20
  | 21 => row_7_21
  | ⟨n+22,h⟩ => by omega

theorem row_8_0 : ∀ v : Fin 23, rightAnswer 8 0 v := by decide

theorem row_8_1 : ∀ v : Fin 23, rightAnswer 8 1 v := by decide

theorem row_8_2 : ∀ v : Fin 23, rightAnswer 8 2 v := by decide

theorem row_8_3 : ∀ v : Fin 23, rightAnswer 8 3 v := by decide

theorem row_8_4 : ∀ v : Fin 23, rightAnswer 8 4 v := by decide

theorem row_8_5 : ∀ v : Fin 23, rightAnswer 8 5 v := by decide

theorem row_8_6 : ∀ v : Fin 23, rightAnswer 8 6 v := by decide

theorem row_8_7 : ∀ v : Fin 23, rightAnswer 8 7 v := by decide

theorem row_8_8 : ∀ v : Fin 23, rightAnswer 8 8 v := by decide

theorem row_8_9 : ∀ v : Fin 23, rightAnswer 8 9 v := by decide

theorem row_8_10 : ∀ v : Fin 23, rightAnswer 8 10 v := by decide

theorem row_8_11 : ∀ v : Fin 23, rightAnswer 8 11 v := by decide

theorem row_8_12 : ∀ v : Fin 23, rightAnswer 8 12 v := by decide

theorem row_8_13 : ∀ v : Fin 23, rightAnswer 8 13 v := by decide

theorem row_8_14 : ∀ v : Fin 23, rightAnswer 8 14 v := by decide

theorem row_8_15 : ∀ v : Fin 23, rightAnswer 8 15 v := by decide

theorem row_8_16 : ∀ v : Fin 23, rightAnswer 8 16 v := by decide

theorem row_8_17 : ∀ v : Fin 23, rightAnswer 8 17 v := by decide

theorem row_8_18 : ∀ v : Fin 23, rightAnswer 8 18 v := by decide

theorem row_8_19 : ∀ v : Fin 23, rightAnswer 8 19 v := by decide

theorem row_8_20 : ∀ v : Fin 23, rightAnswer 8 20 v := by decide

theorem row_8_21 : ∀ v : Fin 23, rightAnswer 8 21 v := by decide

theorem group_8 (u : Fin 22) : ∀ v : Fin 23, rightAnswer 8 u v :=
  match u with
  | 0 => row_8_0
  | 1 => row_8_1
  | 2 => row_8_2
  | 3 => row_8_3
  | 4 => row_8_4
  | 5 => row_8_5
  | 6 => row_8_6
  | 7 => row_8_7
  | 8 => row_8_8
  | 9 => row_8_9
  | 10 => row_8_10
  | 11 => row_8_11
  | 12 => row_8_12
  | 13 => row_8_13
  | 14 => row_8_14
  | 15 => row_8_15
  | 16 => row_8_16
  | 17 => row_8_17
  | 18 => row_8_18
  | 19 => row_8_19
  | 20 => row_8_20
  | 21 => row_8_21
  | ⟨n+22,h⟩ => by omega

theorem recovers_every_input (g : Fin 9) (u : Fin 22) (v : Fin 23) : rightAnswer g u v :=
  match g with
  | 0 => group_0 u v
  | 1 => group_1 u v
  | 2 => group_2 u v
  | 3 => group_3 u v
  | 4 => group_4 u v
  | 5 => group_5 u v
  | 6 => group_6 u v
  | 7 => group_7 u v
  | 8 => group_8 u v
  | ⟨n+9,h⟩ => by omega

theorem thirteen_needed_by_counting : 2^12 < 9*22*23 := by decide
#print axioms depth_verified
#print axioms recovers_every_input
end LocalSorting23
