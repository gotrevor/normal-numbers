/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ForbiddenEscape

/-!
# The `(7, 0, 0)` maximal set: escape iff one of five words recurs (irrational `x`)

The converse of
`ForbiddenEscape.escape700`.

* **`trapped_or_doubling`** (every real `x`): if from `N` on none of the five minimal forbidden
  words `111, 1011, 1101, 00000, 000010` occurs, then either the orbit is eventually inside `c700`,
  or from some `n₀` on the cell exactly doubles (`cell x (n + 1) = 2 cell x n mod 120`) inside
  `Z = {40, 80, 24, 48, 96, 72}`.
* **`doubling_rational`**: exact doubling from `n₀` on forces `fract (2^n₀ x) = cell x n₀ / 120`,
  so `x` is rational.  At the start of the cycle the phase is `1/3, 2/3` or `j/5`.
* **`trapped_of_avoid`**, **`iff700`** (irrational `x`): `Escapes c700 x` iff one of the five words
  recurs in `x`.
* Control: `third_avoids` (`x = 1/3` avoids all five words and has cells `40, 80` forever, so it
  never enters `c700`): the irrationality hypothesis is needed.

**Certificate.**  The state is the cell four steps back plus the four path bits (`16 c + bits`,
1920 states, every one a genuine cell path); an edge appends a bit and is legal iff the six digits
do not end with a forbidden word (`ok6`).  The rank table `rk`
(`experiments/trio_components/converse700.py`, Tarjan emission order of the condensation) never
increases along a legal edge, and it stays equal only inside `c700` or on a doubling edge inside
`Z` (`cert`, `decide +kernel`).  The three cyclic strongly connected components project to the 41
cells of `c700`, to `{40, 80}` and to `{24, 48, 72, 96}`, an independent reproduction of the
11-state product census.  Teeth: without the `Z` clause the certificate fails on exactly the six cycle
edges, and without the fifths cycle on four (`converse700.log`).

**Weight.**  An exact reformulation, for irrational `x`, of `c700`-escape as a five-way recurrence
disjunction in the single stream `x`.  Nothing is decided about `√2`: whether any of the five words
recurs in `√2` is OPEN (`ForbiddenBridge` records the one arithmetic linkage known).
-/

namespace NormalNumbers.SqrtTwoRoutes.Converse700

open NormalNumbers TriplePin DepthOneKeys TrioMaximalComponents ForbiddenEscape

/-- One cell step with bit `b`. -/
def nx (c b : ℕ) : ℕ := (2 * c + b) % 120

/-- No forbidden word ends the six digits `d0 … d5`. -/
def ok6 (d0 d1 d2 d3 d4 d5 : ℕ) : Bool :=
  !(d3 == 1 && d4 == 1 && d5 == 1) && !(d2 == 1 && d3 == 0 && d4 == 1 && d5 == 1) &&
    !(d2 == 1 && d3 == 1 && d4 == 0 && d5 == 1) &&
    !(d1 == 0 && d2 == 0 && d3 == 0 && d4 == 0 && d5 == 0) &&
    !(d0 == 0 && d1 == 0 && d2 == 0 && d3 == 0 && d4 == 1 && d5 == 0)

/-- The doubling cycles `{40, 80}` and `{24, 48, 96, 72}`. -/
def inZ (c : ℕ) : Bool := c == 40 || c == 80 || c == 24 || c == 48 || c == 96 || c == 72

/-- The rank table, `rk[16 c + 8 b₁ + 4 b₂ + 2 b₃ + b₄]` (`converse700.py`). -/
def rk : List ℕ := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
  27, 28, 29, 32, 35, 38, 41, 44, 47, 50, 53, 56, 59, 62, 65, 68, 71, 74, 863, 864, 865, 866, 867,
  868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 30, 31, 33, 34, 36, 37, 39, 40, 42, 43, 45, 46,
  48, 49, 51, 52, 54, 55, 57, 58, 60, 61, 63, 64, 66, 67, 69, 70, 72, 73, 137, 862, 862, 862, 862,
  862, 418, 421, 425, 428, 433, 436, 440, 443, 449, 452, 456, 459, 464, 467, 471, 474, 481, 484,
  488, 491, 496, 499, 503, 506, 516, 523, 531, 538, 547, 862, 629, 862, 862, 862, 282, 862, 645,
  660, 676, 862, 862, 862, 862, 862, 700, 715, 862, 862, 557, 564, 572, 579, 588, 595, 611, 862,
  862, 862, 862, 862, 841, 862, 862, 862, 222, 225, 229, 232, 237, 240, 244, 247, 253, 256, 260,
  263, 268, 271, 275, 278, 285, 288, 292, 295, 105, 136, 862, 862, 862, 862, 751, 862, 862, 862,
  790, 862, 416, 417, 419, 420, 423, 424, 426, 427, 431, 432, 434, 435, 438, 439, 441, 442, 447,
  448, 450, 451, 454, 455, 457, 458, 462, 463, 465, 466, 469, 470, 472, 473, 479, 480, 482, 483,
  486, 487, 489, 490, 494, 495, 497, 498, 501, 502, 504, 505, 512, 515, 519, 522, 527, 530, 534,
  537, 543, 546, 550, 862, 627, 628, 630, 862, 862, 862, 862, 862, 250, 281, 862, 862, 637, 644,
  652, 659, 668, 675, 683, 862, 862, 862, 862, 862, 802, 862, 862, 862, 692, 699, 707, 714, 723,
  862, 862, 862, 553, 556, 560, 563, 568, 571, 575, 578, 584, 587, 591, 594, 603, 610, 862, 862,
  862, 862, 810, 862, 862, 862, 859, 862, 822, 829, 837, 862, 862, 862, 862, 862, 220, 221, 223,
  224, 227, 228, 230, 231, 235, 236, 238, 239, 242, 243, 245, 246, 251, 252, 254, 255, 258, 259,
  261, 262, 266, 267, 269, 270, 273, 274, 276, 277, 283, 284, 286, 287, 290, 291, 293, 294, 89,
  104, 120, 135, 152, 862, 478, 862, 862, 862, 735, 862, 743, 750, 758, 862, 862, 862, 862, 862,
  782, 789, 862, 862, 415, 329, 348, 363, 379, 394, 396, 397, 400, 401, 403, 404, 407, 408, 410,
  411, 299, 300, 302, 303, 306, 307, 309, 310, 314, 315, 317, 318, 321, 322, 324, 325, 330, 331,
  333, 334, 884, 891, 898, 905, 912, 919, 926, 933, 940, 947, 954, 961, 968, 975, 982, 985, 988,
  991, 994, 997, 1000, 1003, 1006, 1009, 1012, 1015, 1018, 1021, 1024, 1027, 1028, 1029, 1030,
  1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046,
  1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 510, 511, 513, 514, 517, 518,
  520, 521, 525, 526, 528, 529, 532, 533, 535, 536, 541, 542, 544, 545, 548, 549, 862, 862, 616,
  617, 619, 620, 623, 624, 626, 862, 862, 862, 862, 862, 581, 862, 862, 862, 234, 249, 265, 280,
  297, 862, 862, 862, 633, 636, 640, 643, 648, 651, 655, 658, 664, 667, 671, 674, 679, 682, 862,
  862, 862, 862, 798, 862, 862, 862, 844, 862, 800, 801, 803, 862, 862, 862, 862, 862, 688, 691,
  695, 698, 703, 706, 710, 713, 719, 722, 726, 862, 862, 862, 862, 862, 551, 552, 554, 555, 558,
  559, 561, 562, 566, 567, 569, 570, 573, 574, 576, 577, 582, 583, 585, 586, 589, 590, 592, 593,
  599, 602, 606, 609, 614, 862, 622, 862, 862, 862, 775, 862, 806, 809, 813, 862, 862, 862, 862,
  862, 848, 851, 862, 862, 818, 821, 825, 828, 833, 836, 840, 862, 862, 862, 862, 862, 856, 862,
  862, 862, 219, 187, 202, 217, 175, 178, 182, 185, 190, 193, 197, 200, 205, 208, 212, 215, 163,
  166, 170, 173, 1060, 1063, 1066, 1069, 1072, 1075, 1078, 1081, 1084, 1087, 1090, 1093, 1096,
  1099, 1102, 1105, 1108, 1111, 1114, 1117, 1120, 1123, 1126, 1129, 1132, 1135, 1138, 1141, 1144,
  1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162,
  1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 81, 88,
  96, 103, 112, 119, 127, 134, 144, 151, 159, 862, 446, 477, 509, 862, 862, 862, 862, 862, 731,
  734, 862, 862, 739, 742, 746, 749, 754, 757, 761, 862, 862, 862, 862, 862, 768, 862, 862, 862,
  778, 781, 785, 788, 793, 862, 862, 862, 415, 414, 313, 328, 340, 347, 355, 362, 371, 378, 386,
  393, 1180, 1183, 1186, 1189, 1192, 1195, 1198, 1201, 1204, 1207, 1210, 1213, 1216, 1219, 1222,
  1225, 1228, 1231, 1234, 1237, 1240, 1243, 1246, 1249, 1252, 1255, 1258, 1261, 1264, 1267, 1268,
  1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284,
  1285, 1286, 1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 880, 883, 887, 890,
  894, 897, 901, 904, 908, 911, 915, 918, 922, 925, 929, 932, 936, 939, 943, 946, 950, 953, 957,
  960, 964, 967, 971, 974, 978, 981, 983, 984, 986, 987, 989, 990, 992, 993, 995, 996, 998, 999,
  1001, 1002, 1004, 1005, 1007, 1008, 1010, 1011, 1013, 1014, 1016, 1017, 1019, 1020, 1022, 1023,
  1025, 1026, 1300, 1303, 1306, 1309, 1312, 1315, 1318, 1321, 1324, 1327, 1330, 1333, 1336, 1339,
  1342, 1345, 1348, 1351, 1354, 1357, 1360, 1363, 1366, 1369, 1372, 1375, 1378, 1381, 1384, 1387,
  1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403,
  1404, 1405, 1406, 1407, 1408, 1409, 1410, 1411, 1412, 1413, 1414, 1415, 1416, 1417, 75, 76, 78,
  79, 82, 83, 85, 86, 90, 91, 93, 94, 97, 98, 100, 101, 106, 107, 109, 110, 113, 114, 116, 117,
  121, 122, 124, 125, 128, 129, 131, 132, 138, 139, 141, 142, 145, 146, 148, 149, 153, 154, 156,
  157, 160, 862, 862, 862, 422, 429, 437, 444, 453, 460, 468, 475, 485, 492, 500, 507, 524, 539,
  862, 862, 862, 862, 661, 862, 862, 862, 716, 862, 565, 580, 596, 862, 862, 862, 862, 862, 226,
  233, 241, 248, 257, 264, 272, 279, 289, 296, 298, 862, 862, 862, 862, 862, 631, 632, 634, 635,
  638, 639, 641, 642, 646, 647, 649, 650, 653, 654, 656, 657, 662, 663, 665, 666, 669, 670, 672,
  673, 677, 678, 680, 681, 684, 862, 685, 862, 862, 862, 728, 862, 796, 797, 799, 862, 862, 862,
  862, 862, 842, 843, 862, 862, 762, 763, 765, 766, 769, 770, 772, 862, 862, 862, 862, 862, 830,
  862, 862, 862, 686, 687, 689, 690, 693, 694, 696, 697, 701, 702, 704, 705, 708, 709, 711, 712,
  717, 718, 720, 721, 724, 725, 862, 862, 862, 862, 795, 862, 862, 862, 845, 862, 415, 364, 395,
  398, 402, 405, 409, 412, 301, 304, 308, 311, 316, 319, 323, 326, 332, 335, 337, 338, 341, 342,
  344, 345, 349, 350, 352, 353, 356, 357, 359, 360, 365, 366, 368, 369, 372, 373, 375, 376, 380,
  381, 383, 384, 387, 388, 390, 391, 597, 598, 600, 601, 604, 605, 607, 608, 612, 613, 615, 862,
  618, 621, 625, 862, 862, 862, 862, 862, 773, 774, 862, 862, 804, 805, 807, 808, 811, 812, 814,
  862, 862, 862, 862, 862, 815, 862, 862, 862, 846, 847, 849, 850, 853, 862, 862, 862, 816, 817,
  819, 820, 823, 824, 826, 827, 831, 832, 834, 835, 838, 839, 862, 862, 862, 862, 858, 862, 862,
  862, 852, 862, 854, 855, 857, 862, 862, 862, 862, 862, 219, 218, 179, 186, 194, 201, 209, 216,
  167, 174, 176, 177, 180, 181, 183, 184, 188, 189, 191, 192, 195, 196, 198, 199, 203, 204, 206,
  207, 210, 211, 213, 214, 161, 162, 164, 165, 168, 169, 171, 172, 1058, 1059, 1061, 1062, 1064,
  1065, 1067, 1068, 1070, 1071, 1073, 1074, 1076, 1077, 1079, 1080, 1082, 1083, 1085, 1086, 1088,
  1089, 1091, 1092, 1094, 1095, 1097, 1098, 1100, 1101, 1103, 1104, 1106, 1107, 1109, 1110, 1112,
  1113, 1115, 1116, 1118, 1119, 1121, 1122, 1124, 1125, 1127, 1128, 1130, 1131, 1133, 1134, 1136,
  1137, 1139, 1140, 1142, 1143, 1145, 1146, 1418, 1419, 1420, 1421, 1422, 1423, 1424, 1425, 1426,
  1427, 1428, 1429, 1430, 1431, 1432, 1433, 1434, 1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442,
  1443, 1444, 1445, 1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458,
  1459, 1460, 1461, 1462, 1463, 1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474,
  1475, 1476, 1477, 77, 80, 84, 87, 92, 95, 99, 102, 108, 111, 115, 118, 123, 126, 130, 133, 140,
  143, 147, 150, 155, 158, 862, 862, 430, 445, 461, 476, 493, 508, 540, 862, 862, 862, 862, 862,
  727, 862, 862, 862, 729, 730, 732, 733, 736, 862, 862, 862, 737, 738, 740, 741, 744, 745, 747,
  748, 752, 753, 755, 756, 759, 760, 862, 862, 862, 862, 861, 862, 862, 862, 860, 862, 764, 767,
  771, 862, 862, 862, 862, 862, 776, 777, 779, 780, 783, 784, 786, 787, 791, 792, 794, 862, 862,
  862, 862, 862, 415, 399, 406, 413, 305, 312, 320, 327, 336, 339, 343, 346, 351, 354, 358, 361,
  367, 370, 374, 377, 382, 385, 389, 392, 1178, 1179, 1181, 1182, 1184, 1185, 1187, 1188, 1190,
  1191, 1193, 1194, 1196, 1197, 1199, 1200, 1202, 1203, 1205, 1206, 1208, 1209, 1211, 1212, 1214,
  1215, 1217, 1218, 1220, 1221, 1223, 1224, 1226, 1227, 1229, 1230, 1232, 1233, 1235, 1236, 1238,
  1239, 1241, 1242, 1244, 1245, 1247, 1248, 1250, 1251, 1253, 1254, 1256, 1257, 1259, 1260, 1262,
  1263, 1265, 1266, 1478, 1479, 1480, 1481, 1482, 1483, 1484, 1485, 1486, 1487, 1488, 1489, 1490,
  1491, 1492, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505, 1506,
  1507, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522,
  1523, 1524, 1525, 1526, 1527, 1528, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 878,
  879, 881, 882, 885, 886, 888, 889, 892, 893, 895, 896, 899, 900, 902, 903, 906, 907, 909, 910,
  913, 914, 916, 917, 920, 921, 923, 924, 927, 928, 930, 931, 934, 935, 937, 938, 941, 942, 944,
  945, 948, 949, 951, 952, 955, 956, 958, 959, 962, 963, 965, 966, 969, 970, 972, 973, 976, 977,
  979, 980, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551,
  1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1563, 1564, 1565, 1566, 1567,
  1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1581, 1582, 1583,
  1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1298, 1299,
  1301, 1302, 1304, 1305, 1307, 1308, 1310, 1311, 1313, 1314, 1316, 1317, 1319, 1320, 1322, 1323,
  1325, 1326, 1328, 1329, 1331, 1332, 1334, 1335, 1337, 1338, 1340, 1341, 1343, 1344, 1346, 1347,
  1349, 1350, 1352, 1353, 1355, 1356, 1358, 1359, 1361, 1362, 1364, 1365, 1367, 1368, 1370, 1371,
  1373, 1374, 1376, 1377, 1379, 1380, 1382, 1383, 1385, 1386, 1598, 1599, 1600, 1601, 1602, 1603,
  1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619,
  1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 1635,
  1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651,
  1652, 1653, 1654, 1655, 1656, 1657]

/-- The rank of the state (cell `c`, then bits `b₁ … b₄`). -/
def r (c b1 b2 b3 b4 : ℕ) : ℕ := rk.getD (16 * c + 8 * b1 + 4 * b2 + 2 * b3 + b4) 0

/-- The certificate's claim at one cell `c` (v4.36 port: named so `cert` can be checked in
chunks; one `decide +kernel` over all 120 cells needs more than 13 GB at v4.36.0, and the
cost per cell grows with `c`). -/
abbrev CertAt (c : ℕ) : Prop :=
  ∀ b1 < 2, ∀ b2 < 2, ∀ b3 < 2, ∀ b4 < 2, ∀ b5 < 2,
    ok6 (c / 60) (nx c b1 / 60) (nx (nx c b1) b2 / 60) (nx (nx (nx c b1) b2) b3 / 60)
      (nx (nx (nx (nx c b1) b2) b3) b4 / 60) (nx (nx (nx (nx (nx c b1) b2) b3) b4) b5 / 60) =
        true →
    r (nx c b1) b2 b3 b4 b5 < r c b1 b2 b3 b4 ∨
      (r (nx c b1) b2 b3 b4 b5 = r c b1 b2 b3 b4 ∧
        ((c700.testBit c && c700.testBit (nx c b1)) = true ∨ (inZ c = true ∧ b1 = 0)))

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk0 : ∀ i < 5, CertAt (5 * 0 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk1 : ∀ i < 5, CertAt (5 * 1 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk2 : ∀ i < 5, CertAt (5 * 2 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk3 : ∀ i < 5, CertAt (5 * 3 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk4 : ∀ i < 5, CertAt (5 * 4 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk5 : ∀ i < 5, CertAt (5 * 5 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk6 : ∀ i < 5, CertAt (5 * 6 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk7 : ∀ i < 5, CertAt (5 * 7 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk8 : ∀ i < 5, CertAt (5 * 8 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk9 : ∀ i < 5, CertAt (5 * 9 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk10 : ∀ i < 5, CertAt (5 * 10 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk11 : ∀ i < 5, CertAt (5 * 11 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk12 : ∀ i < 5, CertAt (5 * 12 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk13 : ∀ i < 5, CertAt (5 * 13 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk14 : ∀ i < 5, CertAt (5 * 14 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk15 : ∀ i < 5, CertAt (5 * 15 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk16 : ∀ i < 5, CertAt (5 * 16 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk17 : ∀ i < 5, CertAt (5 * 17 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk18 : ∀ i < 5, CertAt (5 * 18 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk19 : ∀ i < 5, CertAt (5 * 19 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk20 : ∀ i < 5, CertAt (5 * 20 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk21 : ∀ i < 5, CertAt (5 * 21 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk22 : ∀ i < 5, CertAt (5 * 22 + i) := by
  decide +kernel

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem cert_chunk23 : ∀ i < 5, CertAt (5 * 23 + i) := by
  decide +kernel

/-- **The certificate.** -/
theorem cert : ∀ c < 120, ∀ b1 < 2, ∀ b2 < 2, ∀ b3 < 2, ∀ b4 < 2, ∀ b5 < 2,
    ok6 (c / 60) (nx c b1 / 60) (nx (nx c b1) b2 / 60) (nx (nx (nx c b1) b2) b3 / 60)
      (nx (nx (nx (nx c b1) b2) b3) b4 / 60) (nx (nx (nx (nx (nx c b1) b2) b3) b4) b5 / 60) =
        true →
    r (nx c b1) b2 b3 b4 b5 < r c b1 b2 b3 b4 ∨
      (r (nx c b1) b2 b3 b4 b5 = r c b1 b2 b3 b4 ∧
        ((c700.testBit c && c700.testBit (nx c b1)) = true ∨ (inZ c = true ∧ b1 = 0))) := by
  -- v4.36 port: checked in 24 five-cell chunks (`cert_chunk0` … `cert_chunk23`).
  intro c hc
  obtain ⟨q, i, hi, rfl⟩ : ∃ q i, i < 5 ∧ c = 5 * q + i :=
    ⟨c / 5, c % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod c 5).symm⟩
  have hq : q < 24 := by omega
  interval_cases q
  · exact cert_chunk0 i hi
  · exact cert_chunk1 i hi
  · exact cert_chunk2 i hi
  · exact cert_chunk3 i hi
  · exact cert_chunk4 i hi
  · exact cert_chunk5 i hi
  · exact cert_chunk6 i hi
  · exact cert_chunk7 i hi
  · exact cert_chunk8 i hi
  · exact cert_chunk9 i hi
  · exact cert_chunk10 i hi
  · exact cert_chunk11 i hi
  · exact cert_chunk12 i hi
  · exact cert_chunk13 i hi
  · exact cert_chunk14 i hi
  · exact cert_chunk15 i hi
  · exact cert_chunk16 i hi
  · exact cert_chunk17 i hi
  · exact cert_chunk18 i hi
  · exact cert_chunk19 i hi
  · exact cert_chunk20 i hi
  · exact cert_chunk21 i hi
  · exact cert_chunk22 i hi
  · exact cert_chunk23 i hi

theorem Z_disj : ∀ c < 120, inZ c = true → c700.testBit c = false := by decide

theorem Z_double : ∀ c < 120, inZ c = true → inZ (nx c 0) = true := by decide

/-! ## The walk -/

/-- The path bit into step `n + 1`. -/
noncomputable def β (x : ℝ) (n : ℕ) : ℕ := cell x (n + 1) % 2

theorem β_lt (x : ℝ) (n : ℕ) : β x n < 2 := Nat.mod_lt _ (by norm_num)

theorem step_eq (x : ℝ) (n : ℕ) : nx (cell x n) (β x n) = cell x (n + 1) := by
  unfold nx β
  rcases cell_succ x n with h | h <;> omega

/-- No forbidden word at any position `≥ N`. -/
def Avoid (x : ℝ) (N : ℕ) : Prop := ∀ n, N ≤ n → ∀ u ∈ forb700, ¬ OccursAt 2 x u n

theorem dg_le1 (x : ℝ) (n : ℕ) : dg x n ≤ 1 := by
  rw [DepthOneKeys.dg_cell]; have := (cell_bounds x n).2.2; omega

theorem occ_of {x : ℝ} {u : List ℕ} {n : ℕ} (h : ∀ j < u.length, dg x (n + j) = u.getD j 0) :
    OccursAt 2 x u n := by
  intro j hj
  have := h j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  exact this

set_option synthInstance.maxSize 65536 in
set_option synthInstance.maxHeartbeats 2000000 in
theorem ok6_cases : ∀ d0 ≤ 1, ∀ d1 ≤ 1, ∀ d2 ≤ 1, ∀ d3 ≤ 1, ∀ d4 ≤ 1, ∀ d5 ≤ 1,
    ok6 d0 d1 d2 d3 d4 d5 = false →
    (d3 = 1 ∧ d4 = 1 ∧ d5 = 1) ∨ (d2 = 1 ∧ d3 = 0 ∧ d4 = 1 ∧ d5 = 1) ∨
      (d2 = 1 ∧ d3 = 1 ∧ d4 = 0 ∧ d5 = 1) ∨ (d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 0 ∧ d5 = 0) ∨
      (d0 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ d4 = 1 ∧ d5 = 0) := by decide

theorem ok_of_avoid {x : ℝ} {N : ℕ} (hA : Avoid x N) {m : ℕ} (hm : N ≤ m) :
    ok6 (dg x m) (dg x (m + 1)) (dg x (m + 2)) (dg x (m + 3)) (dg x (m + 4)) (dg x (m + 5)) =
      true := by
  by_contra hne
  have hf := Bool.eq_false_iff.2 hne
  have h := ok6_cases _ (dg_le1 x m) _ (dg_le1 x _) _ (dg_le1 x _) _ (dg_le1 x _) _
    (dg_le1 x _) _ (dg_le1 x _) hf
  have mem : ∀ u ∈ forb700, ∀ k, OccursAt 2 x u (m + k) → False := fun u hu k ho =>
    hA (m + k) (by omega) u hu ho
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e, f⟩
  · refine mem [1, 1, 1] (by simp [forb700]) 3 (occ_of fun j hj => ?_)
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp_all
  · refine mem [1, 0, 1, 1] (by simp [forb700]) 2 (occ_of fun j hj => ?_)
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp_all
  · refine mem [1, 1, 0, 1] (by simp [forb700]) 2 (occ_of fun j hj => ?_)
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp_all
  · refine mem [0, 0, 0, 0, 0] (by simp [forb700]) 1 (occ_of fun j hj => ?_)
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp_all
  · refine mem [0, 0, 0, 0, 1, 0] (by simp [forb700]) 0 (occ_of fun j hj => ?_)
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp_all

/-- The rank along the orbit, from `N`. -/
noncomputable def f (x : ℝ) (N k : ℕ) : ℕ :=
  r (cell x (N + k)) (β x (N + k)) (β x (N + k + 1)) (β x (N + k + 2)) (β x (N + k + 3))

theorem walk_cert {x : ℝ} {N : ℕ} (hA : Avoid x N) (k : ℕ) :
    f x N (k + 1) < f x N k ∨ (f x N (k + 1) = f x N k ∧
      ((c700.testBit (cell x (N + k)) && c700.testBit (cell x (N + k + 1))) = true ∨
        (inZ (cell x (N + k)) = true ∧ β x (N + k) = 0))) := by
  set m := N + k with hmdef
  have e1 := step_eq x m
  have e2 : nx (cell x (m + 1)) (β x (m + 1)) = cell x (m + 2) := step_eq x (m + 1)
  have e3 : nx (cell x (m + 2)) (β x (m + 2)) = cell x (m + 3) := step_eq x (m + 2)
  have e4 : nx (cell x (m + 3)) (β x (m + 3)) = cell x (m + 4) := step_eq x (m + 3)
  have e5 : nx (cell x (m + 4)) (β x (m + 4)) = cell x (m + 5) := step_eq x (m + 4)
  have key := cert (cell x m) (cell_bounds x m).2.2 _ (β_lt x m) _ (β_lt x (m + 1)) _
    (β_lt x (m + 2)) _ (β_lt x (m + 3)) _ (β_lt x (m + 4))
  rw [e1, e2, e3, e4, e5] at key
  have hok := ok_of_avoid hA (m := m) (by omega)
  simp only [DepthOneKeys.dg_cell] at hok
  have hf1 : f x N (k + 1) = r (cell x (m + 1)) (β x (m + 1)) (β x (m + 2)) (β x (m + 3))
      (β x (m + 4)) := by
    simp only [f, hmdef]; ring_nf
  have hf0 : f x N k = r (cell x m) (β x m) (β x (m + 1)) (β x (m + 2)) (β x (m + 3)) := rfl
  rw [hf1, hf0]
  exact key hok

theorem exists_const (g : ℕ → ℕ) (hg : ∀ k, g (k + 1) ≤ g k) : ∃ K, ∀ j ≥ K, g j = g K := by
  classical
  have hex : ∃ v, ∃ k, g k = v := ⟨g 0, 0, rfl⟩
  obtain ⟨K, hK⟩ := Nat.find_spec hex
  have anti : Antitone g := antitone_nat_of_succ_le hg
  refine ⟨K, fun j hj => le_antisymm (anti hj) ?_⟩
  rw [hK]
  exact Nat.find_min' hex ⟨j, rfl⟩

/-- **The all-real dichotomy.** -/
theorem trapped_or_doubling {x : ℝ} {N : ℕ} (hA : Avoid x N) :
    (∃ M, ∀ n ≥ M, c700.testBit (cell x n) = true) ∨
      ∃ n₀, ∀ k, inZ (cell x (n₀ + k)) = true ∧
        cell x (n₀ + k + 1) = 2 * cell x (n₀ + k) % 120 := by
  obtain ⟨K, hK⟩ := exists_const (f x N) (fun k => by
    rcases walk_cert hA k with h | h
    · exact h.le
    · exact h.1.le)
  have hpair : ∀ k ≥ K,
      (c700.testBit (cell x (N + k)) && c700.testBit (cell x (N + k + 1))) = true ∨
        (inZ (cell x (N + k)) = true ∧ β x (N + k) = 0) := by
    intro k hk
    rcases walk_cert hA k with h | h
    · have e1 := hK k hk; have e2 := hK (k + 1) (by omega); omega
    · exact h.2
  have hc : ∀ n, cell x n < 120 := fun n => (cell_bounds x n).2.2
  rcases hpair K le_rfl with hm | ⟨hz, -⟩
  · left
    have hall : ∀ k, c700.testBit (cell x (N + (K + k))) = true := by
      intro k
      induction k with
      | zero => simp only [Bool.and_eq_true] at hm; simpa using hm.1
      | succ k ih =>
        rcases hpair (K + k) (by omega) with h2 | ⟨h1, -⟩
        · simp only [Bool.and_eq_true] at h2
          rw [show N + (K + (k + 1)) = N + (K + k) + 1 by ring]; exact h2.2
        · rw [Z_disj _ (hc _) h1] at ih; exact absurd ih (by decide)
    refine ⟨N + K, fun n hn => ?_⟩
    have := hall (n - (N + K))
    rwa [show N + (K + (n - (N + K))) = n by omega] at this
  · right
    have hall : ∀ k, inZ (cell x (N + K + k)) = true ∧ β x (N + K + k) = 0 := by
      intro k
      induction k with
      | zero =>
        rcases hpair K le_rfl with h2 | h2
        · simp only [Bool.and_eq_true] at h2
          rw [Z_disj _ (hc _) hz] at h2; exact absurd h2.1 (by decide)
        · simpa using h2
      | succ k ih =>
        have hnext : inZ (cell x (N + K + (k + 1))) = true := by
          have e := step_eq x (N + K + k)
          rw [ih.2] at e
          rw [show N + K + (k + 1) = N + K + k + 1 by ring, ← e]
          exact Z_double _ (hc _) ih.1
        refine ⟨hnext, ?_⟩
        rcases hpair (K + (k + 1)) (by omega) with h2 | h2
        · simp only [Bool.and_eq_true] at h2
          rw [← add_assoc, Z_disj _ (hc _) hnext] at h2; exact absurd h2.1 (by decide)
        · rw [← add_assoc] at h2; exact h2.2
    refine ⟨N + K, fun k => ⟨(hall k).1, ?_⟩⟩
    have e := step_eq x (N + K + k)
    rw [(hall k).2] at e
    unfold nx at e
    omega

/-! ## Exact doubling is rational -/

theorem err_double {x : ℝ} {n : ℕ} (h : cell x (n + 1) = 2 * cell x n % 120) :
    120 * Int.fract (2 ^ (n + 1) * x) - cell x (n + 1) =
      2 * (120 * Int.fract (2 ^ n * x) - cell x n) := by
  set y := Int.fract (2 ^ n * x)
  set c := cell x n
  have hc : c < 120 := (cell_bounds x n).2.2
  have hy : Int.fract (2 ^ (n + 1) * x) = Int.fract (2 * y) := by
    rw [MenuCoverEleven.fract_two_mul_fract, show (2 : ℝ) ^ (n + 1) * x = 2 * (2 ^ n * x) by ring]
  have hfl : (⌊2 * y⌋ : ℝ) = ((c / 60 : ℕ) : ℝ) := by
    have h1 := PairSqrtCount.dg_eq_floor x n
    rw [DepthOneKeys.dg_cell] at h1
    rw [← h1]; push_cast; rfl
  have hmod : 2 * c % 120 + 120 * (c / 60) = 2 * c := by omega
  have hmodR : ((2 * c % 120 : ℕ) : ℝ) = 2 * c - 120 * ((c / 60 : ℕ) : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) hmod
    push_cast at this ⊢
    linarith
  rw [hy, h, hmodR, Int.fract, hfl]
  ring

/-- **Exact doubling from `n₀` on forces `x` rational.** -/
theorem doubling_rational {x : ℝ} {n₀ : ℕ}
    (h : ∀ k, cell x (n₀ + k + 1) = 2 * cell x (n₀ + k) % 120) : ¬ Irrational x := by
  intro hx
  set e : ℕ → ℝ := fun k => 120 * Int.fract (2 ^ (n₀ + k) * x) - cell x (n₀ + k)
  have he : ∀ k, e k = 2 ^ k * e 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := err_double (h k)
      simp only [e] at ih ⊢
      rw [show n₀ + (k + 1) = n₀ + k + 1 by ring, hd, ih, pow_succ]
      ring
  have hb : ∀ k, 0 ≤ e k ∧ e k < 1 := by
    intro k
    obtain ⟨a1, a2, -⟩ := cell_bounds x (n₀ + k)
    exact ⟨by simp only [e]; linarith, by simp only [e]; linarith⟩
  have h0 : e 0 = 0 := by
    by_contra hne
    have hpos : 0 < e 0 := lt_of_le_of_ne (hb 0).1 (Ne.symm hne)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / e 0) (by norm_num : (1 : ℝ) < 2)
    have := (hb k).2
    rw [he k] at this
    rw [div_lt_iff₀ hpos] at hk
    linarith
  have hfr : Int.fract (2 ^ n₀ * x) = ((cell x n₀ / 120 : ℚ) : ℝ) := by
    have := h0
    simp only [e, add_zero] at this
    push_cast
    linarith
  have hirr : Irrational (2 ^ n₀ * x - ⌊2 ^ n₀ * x⌋) := by
    have h2 : Irrational (((2 ^ n₀ : ℚ) : ℝ) * x) := hx.ratCast_mul (by positivity)
    push_cast at h2
    exact h2.sub_intCast _
  exact hirr.ne_rat _ (by rw [← hfr]; rfl)

/-! ## The criterion -/

/-- **Converse** (irrational `x`): avoiding the five words from `N` on traps the orbit in `c700`. -/
theorem trapped_of_avoid {x : ℝ} (hx : Irrational x) {N : ℕ} (hA : Avoid x N) :
    ∃ M, ∀ n ≥ M, c700.testBit (cell x n) = true := by
  rcases trapped_or_doubling hA with h | ⟨n₀, h⟩
  · exact h
  · exact absurd hx (doubling_rational fun k => (h k).2)

theorem uniform_of_list {P : List ℕ → ℕ → Prop} :
    ∀ L : List (List ℕ), (∀ u ∈ L, ∃ N, ∀ n, N ≤ n → P u n) →
      ∃ N, ∀ n, N ≤ n → ∀ u ∈ L, P u n
  | [], _ => ⟨0, fun _ _ _ hu => by simp at hu⟩
  | v :: L, h => by
    obtain ⟨N₁, h₁⟩ := h v (by simp)
    obtain ⟨N₂, h₂⟩ := uniform_of_list L fun u hu => h u (by simp [hu])
    refine ⟨max N₁ N₂, fun n hn u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h₁ n (le_of_max_le_left hn)
    · exact h₂ n (le_of_max_le_right hn) u hu

/-- **The criterion** (irrational `x`): `x` escapes `c700` iff one of the five words recurs. -/
theorem iff700 {x : ℝ} (hx : Irrational x) :
    Escapes c700 x ↔ ∃ u ∈ forb700, ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x u n := by
  refine ⟨fun hE => ?_, escape700⟩
  by_contra hno
  push Not at hno
  obtain ⟨N, hN⟩ := uniform_of_list (P := fun u n => ¬ OccursAt 2 x u n) forb700
    fun u hu => by
      obtain ⟨N, hN⟩ := hno u hu
      exact ⟨N, fun n hn ho => hN n hn ho⟩
  obtain ⟨M, hM⟩ := trapped_of_avoid hx (N := N) fun n hn u hu => hN n hn u hu
  obtain ⟨n, hn, hb⟩ := hE M
  rw [hM n hn] at hb
  exact absurd hb (by decide)

/-! ## Control: `1/3` -/

theorem third_fract (n : ℕ) :
    Int.fract (2 ^ n * (1 / 3 : ℝ)) = if n % 2 = 0 then 1 / 3 else 2 / 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · norm_num [Int.fract_eq_iff]
    · norm_num [Int.fract_eq_iff]
    · have h := ih n (by omega)
      have e : (2 : ℝ) ^ (n + 2) * (1 / 3) = 2 ^ n * (1 / 3) + ((2 ^ n : ℕ) : ℤ) := by
        push_cast; ring
      rw [e, Int.fract_add_intCast, h, show (n + 1 + 1) % 2 = n % 2 by omega]

theorem third_cell (n : ℕ) : cell (1 / 3 : ℝ) n = if n % 2 = 0 then 40 else 80 := by
  unfold cell
  rw [third_fract]
  split_ifs <;> norm_num

theorem third_dg (n : ℕ) : dg (1 / 3 : ℝ) n = n % 2 := by
  rw [DepthOneKeys.dg_cell, third_cell]
  split_ifs <;> omega

/-- **Control**: `1/3` avoids all five words, yet never enters `c700` (its cells are `40, 80`); so
the irrationality hypothesis of `trapped_of_avoid` and `iff700` cannot be dropped. -/
theorem third_avoids : Avoid (1 / 3 : ℝ) 0 ∧ ∀ n, c700.testBit (cell (1 / 3 : ℝ) n) = false := by
  refine ⟨fun n _ u hu ho => ?_, fun n => ?_⟩
  · have hd : ∀ j (hj : j < u.length), dg (1 / 3 : ℝ) (n + j) = u[j] := ho
    simp only [forb700, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · have a := hd 0 (by simp); have b := hd 1 (by simp)
      simp only [third_dg] at a b; simp at a b; omega
    · have a := hd 2 (by simp); have b := hd 3 (by simp)
      simp only [third_dg] at a b; simp at a b; omega
    · have a := hd 0 (by simp); have b := hd 1 (by simp)
      simp only [third_dg] at a b; simp at a b; omega
    · have a := hd 0 (by simp); have b := hd 1 (by simp)
      simp only [third_dg] at a b; simp at a b; omega
    · have a := hd 0 (by simp); have b := hd 1 (by simp)
      simp only [third_dg] at a b; simp at a b; omega
  · rw [third_cell]; split_ifs <;> decide

end NormalNumbers.SqrtTwoRoutes.Converse700
