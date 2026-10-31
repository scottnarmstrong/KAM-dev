/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.FormatK
public import KAM.LG00Cert.FormatQ
public import KAM.LG00Cert.Kernel.DecodeChunks
public import KAM.LG00Cert.Kernel.Ranges
public import KAM.Certificate.Torsion.Models
public import KAM.CertificateSharp.Kernel.SegChain
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.T1428
public import KAM.LG00Cert.Low.T1429
public import KAM.LG00Cert.Low.T1430
public import KAM.LG00Cert.Low.T1431
public import KAM.LG00Cert.Low.T1432
public import KAM.LG00Cert.Low.T1433
public import KAM.LG00Cert.Low.T1434
public import KAM.LG00Cert.Low.T1435
public import KAM.LG00Cert.Low.T1436
public import KAM.LG00Cert.Low.T1437
public import KAM.LG00Cert.Low.T1438
public import KAM.LG00Cert.Low.T1439
public import KAM.LG00Cert.Low.T1440
public import KAM.LG00Cert.Low.T1441
public import KAM.LG00Cert.Low.T1442
public import KAM.LG00Cert.Low.T1443
public import KAM.LG00Cert.Low.T1444
public import KAM.LG00Cert.Low.T1445
public import KAM.LG00Cert.Low.T1446
public import KAM.LG00Cert.Low.T1447
public import KAM.LG00Cert.Low.T1448
public import KAM.LG00Cert.Low.T1449
public import KAM.LG00Cert.Low.T1450
public import KAM.LG00Cert.Low.T1451
public import KAM.LG00Cert.Low.T1452
public import KAM.LG00Cert.Low.T1453
public import KAM.LG00Cert.Low.T1464
public import KAM.LG00Cert.Low.T1465
public import KAM.LG00Cert.Low.T1466
public import KAM.LG00Cert.Low.T1467
public import KAM.LG00Cert.Low.T1468
public import KAM.LG00Cert.Low.T1469
public import KAM.LG00Cert.Low.T1470
public import KAM.LG00Cert.Low.T1471
public import KAM.LG00Cert.Low.T1472
public import KAM.LG00Cert.Low.T1473
public import KAM.LG00Cert.Low.T1474
public import KAM.LG00Cert.Low.T1475
public import KAM.LG00Cert.Low.T1476
public import KAM.LG00Cert.Low.T1477
public import KAM.LG00Cert.Low.T1478
public import KAM.LG00Cert.Low.T1479
public import KAM.LG00Cert.Low.T1483
public import KAM.LG00Cert.Low.T1487
public import KAM.LG00Cert.Low.T1491
public import KAM.LG00Cert.Low.T1496
public import KAM.LG00Cert.Low.T1501
public import KAM.LG00Cert.Low.T1505
public import KAM.LG00Cert.Low.T1509
public import KAM.LG00Cert.Low.T1514
public import KAM.LG00Cert.Low.T1519
public import KAM.LG00Cert.Low.T1523
public import KAM.LG00Cert.Low.T1527
public import KAM.LG00Cert.Low.T1532
public import KAM.LG00Cert.Low.T1537
public import KAM.LG00Cert.Low.T1542
public import KAM.LG00Cert.Low.T1547
public import KAM.LG00Cert.Low.T1548
public import KAM.LG00Cert.Low.T1552
public import KAM.LG00Cert.Low.T1557
public import KAM.LG00Cert.Low.T1558
public import KAM.LG00Cert.Low.T1559
public import KAM.LG00Cert.Low.T1560
public import KAM.LG00Cert.Low.T1564
public import KAM.LG00Cert.Low.T1565
public import KAM.LG00Cert.Low.T1566
public import KAM.LG00Cert.Low.T1567
public import KAM.LG00Cert.Low.T1568
public import KAM.LG00Cert.Low.T1569
public import KAM.LG00Cert.Low.T1570
public import KAM.LG00Cert.Low.T1571
public import KAM.LG00Cert.Low.T1572
public import KAM.LG00Cert.Low.T1573
public import KAM.LG00Cert.Low.T1574
public import KAM.LG00Cert.Low.T1575
public import KAM.LG00Cert.Low.T1576
public import KAM.LG00Cert.Low.T1577
public import KAM.LG00Cert.Low.T1578
public import KAM.LG00Cert.Low.T1579
public import KAM.LG00Cert.Low.T1580
public import KAM.LG00Cert.Low.T1581
public import KAM.LG00Cert.Low.T1582
public import KAM.LG00Cert.Low.T1583
public import KAM.LG00Cert.Low.T1584
public import KAM.LG00Cert.Low.T1585
public import KAM.LG00Cert.Low.T1586
public import KAM.LG00Cert.Low.T1587
public import KAM.LG00Cert.Low.T1588
public import KAM.LG00Cert.Low.T1589
public import KAM.LG00Cert.Low.T1590
public import KAM.LG00Cert.Low.T1591
public import KAM.LG00Cert.Low.T1592
public import KAM.LG00Cert.Low.T1593
public import KAM.LG00Cert.Low.T1594
public import KAM.LG00Cert.Low.T1595
public import KAM.LG00Cert.Low.T1596
public import KAM.LG00Cert.Low.T1597
public import KAM.LG00Cert.Low.T1598
public import KAM.LG00Cert.Low.T1599
public import KAM.LG00Cert.Low.T1600
public import KAM.LG00Cert.Low.T1601
public import KAM.LG00Cert.Low.T1602
public import KAM.LG00Cert.Low.T1603
public import KAM.LG00Cert.Low.T1604
public import KAM.LG00Cert.Low.T1605
public import KAM.LG00Cert.Low.T1606
public import KAM.LG00Cert.Low.T1607
public import KAM.LG00Cert.Low.T1608
public import KAM.LG00Cert.Low.T1609
public import KAM.LG00Cert.Low.T1610
public import KAM.LG00Cert.Low.T1611
public import KAM.LG00Cert.Low.T1612
public import KAM.LG00Cert.Low.T1613
public import KAM.LG00Cert.Low.T1614
public import KAM.LG00Cert.Low.T1615
public import KAM.LG00Cert.Low.T1616
public import KAM.LG00Cert.Low.T1617
public import KAM.LG00Cert.Low.T1618
public import KAM.LG00Cert.Low.T1619
public import KAM.LG00Cert.Low.T1620
public import KAM.LG00Cert.Low.T1621
public import KAM.LG00Cert.Low.T1622
public import KAM.LG00Cert.Low.T1623
public import KAM.LG00Cert.Low.T1624
public import KAM.LG00Cert.Low.T1634
public import KAM.LG00Cert.Low.T1635
public import KAM.LG00Cert.Low.T1636
public import KAM.LG00Cert.Low.T1637
public import KAM.LG00Cert.Low.T1638
public import KAM.LG00Cert.Low.T1639
public import KAM.LG00Cert.Low.T1640
public import KAM.LG00Cert.Low.T1641
public import KAM.LG00Cert.Low.T1642
public import KAM.LG00Cert.Low.T1643
public import KAM.LG00Cert.Low.T1644
public import KAM.LG00Cert.Low.T1645
public import KAM.LG00Cert.Low.T1646
public import KAM.LG00Cert.Low.T1647
public import KAM.LG00Cert.Low.T1648
public import KAM.LG00Cert.Low.T1649
public import KAM.LG00Cert.Low.T1660
public import KAM.LG00Cert.Low.T1661
public import KAM.LG00Cert.Low.T1662
public import KAM.LG00Cert.Low.T1663
public import KAM.LG00Cert.Low.T1664
public import KAM.LG00Cert.Low.T1665
public import KAM.LG00Cert.Low.T1666
public import KAM.LG00Cert.Low.T1667
public import KAM.LG00Cert.Low.T1668
public import KAM.LG00Cert.Low.T1669
public import KAM.LG00Cert.Low.T1670
public import KAM.LG00Cert.Low.T1671
public import KAM.LG00Cert.Low.T1672
public import KAM.LG00Cert.Low.T1673
public import KAM.LG00Cert.Low.T1674
public import KAM.LG00Cert.Low.T1675
public import KAM.LG00Cert.Low.T1679
public import KAM.LG00Cert.Low.T1683
public import KAM.LG00Cert.Low.T1687
public import KAM.LG00Cert.Low.T1692
public import KAM.LG00Cert.Low.T1696
public import KAM.LG00Cert.Low.T1700
public import KAM.LG00Cert.Low.T1705
public import KAM.LG00Cert.Low.T1709
public import KAM.LG00Cert.Low.T1713
public import KAM.LG00Cert.Low.T1718
public import KAM.LG00Cert.Low.T1723
public import KAM.LG00Cert.Low.T1728
public import KAM.LG00Cert.Low.T1729
public import KAM.LG00Cert.Low.T1730
public import KAM.LG00Cert.Low.T1733
public import KAM.LG00Cert.Low.T1737
public import KAM.LG00Cert.Low.T1741
public import KAM.LG00Cert.Low.T1745
public import KAM.LG00Cert.Low.T1749
public import KAM.LG00Cert.Low.T1753
public import KAM.LG00Cert.Low.T1757
public import KAM.LG00Cert.Low.T1761
public import KAM.LG00Cert.Low.T1765
public import KAM.LG00Cert.Low.T1769
public import KAM.LG00Cert.Low.T1773
public import KAM.LG00Cert.Low.T1777
public import KAM.LG00Cert.Low.T1781
public import KAM.LG00Cert.Low.T1785
public import KAM.LG00Cert.Low.T1789
public import KAM.LG00Cert.Low.T1793
public import KAM.LG00Cert.Low.T1797
public import KAM.LG00Cert.Low.T1801
public import KAM.LG00Cert.Low.T1805
public import KAM.LG00Cert.Low.T1809
public import KAM.LG00Cert.Low.T1813
public import KAM.LG00Cert.Low.T1817
public import KAM.LG00Cert.Low.T1821
public import KAM.LG00Cert.Low.T1825
public import KAM.LG00Cert.Low.T1829
public import KAM.LG00Cert.Low.T1833
public import KAM.LG00Cert.Low.T1837
public import KAM.LG00Cert.Low.T1841
public import KAM.LG00Cert.Low.T1845
public import KAM.LG00Cert.Low.T1849
public import KAM.LG00Cert.Low.T1853
public import KAM.LG00Cert.Low.T1857
public import KAM.LG00Cert.Low.T1861
public import KAM.LG00Cert.Low.T1865
public import KAM.LG00Cert.Low.T1869
public import KAM.LG00Cert.Low.T1873
public import KAM.LG00Cert.Low.T1877
public import KAM.LG00Cert.Low.T1881
public import KAM.LG00Cert.Low.T1885
public import KAM.LG00Cert.Low.T1889
public import KAM.LG00Cert.Low.T1893
public import KAM.LG00Cert.Low.T1897
public import KAM.LG00Cert.Low.T1898
public import KAM.LG00Cert.Low.T1899
public import KAM.LG00Cert.Low.T1900
public import KAM.LG00Cert.Low.T1901
public import KAM.LG00Cert.Low.T1902
public import KAM.LG00Cert.Low.T1903
public import KAM.LG00Cert.Low.T1907
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1908 (generated)

Pieces: Segs7 (assembly), Segs8 (assembly), Segs9 (assembly), SegsAll (assembly), Compose
  (assembly).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegsOkLow_7 :
    ∀ j, 896 ≤ j → j < 1024 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 960 (range_join 928 (range_join 912 (range_join 904 (range_join 900 (range_join 898
    (range_join 897 (range_one 896 lg00SegLow_896) (range_one 897 lg00SegLow_897)) (range_join 899
    (range_one 898 lg00SegLow_898) (range_one 899 lg00SegLow_899))) (range_join 902 (range_join 901
    (range_one 900 lg00SegLow_900) (range_one 901 lg00SegLow_901)) (range_join 903 (range_one 902
    lg00SegLow_902) (range_one 903 lg00SegLow_903)))) (range_join 908 (range_join 906 (range_join
    905 (range_one 904 lg00SegLow_904) (range_one 905 lg00SegLow_905)) (range_join 907 (range_one
    906 lg00SegLow_906) (range_one 907 lg00SegLow_907))) (range_join 910 (range_join 909 (range_one
    908 lg00SegLow_908) (range_one 909 lg00SegLow_909)) (range_join 911 (range_one 910
    lg00SegLow_910) (range_one 911 lg00SegLow_911))))) (range_join 920 (range_join 916 (range_join
    914 (range_join 913 (range_one 912 lg00SegLow_912) (range_one 913 lg00SegLow_913)) (range_join
    915 (range_one 914 lg00SegLow_914) (range_one 915 lg00SegLow_915))) (range_join 918 (range_join
    917 (range_one 916 lg00SegLow_916) (range_one 917 lg00SegLow_917)) (range_join 919 (range_one
    918 lg00SegLow_918) (range_one 919 lg00SegLow_919)))) (range_join 924 (range_join 922
    (range_join 921 (range_one 920 lg00SegLow_920) (range_one 921 lg00SegLow_921)) (range_join 923
    (range_one 922 lg00SegLow_922) (range_one 923 lg00SegLow_923))) (range_join 926 (range_join 925
    (range_one 924 lg00SegLow_924) (range_one 925 lg00SegLow_925)) (range_join 927 (range_one 926
    lg00SegLow_926) (range_one 927 lg00SegLow_927)))))) (range_join 944 (range_join 936 (range_join
    932 (range_join 930 (range_join 929 (range_one 928 lg00SegLow_928) (range_one 929
    lg00SegLow_929)) (range_join 931 (range_one 930 lg00SegLow_930) (range_one 931
    lg00SegLow_931))) (range_join 934 (range_join 933 (range_one 932 lg00SegLow_932) (range_one 933
    lg00SegLow_933)) (range_join 935 (range_one 934 lg00SegLow_934) (range_one 935
    lg00SegLow_935)))) (range_join 940 (range_join 938 (range_join 937 (range_one 936
    lg00SegLow_936) (range_one 937 lg00SegLow_937)) (range_join 939 (range_one 938 lg00SegLow_938)
    (range_one 939 lg00SegLow_939))) (range_join 942 (range_join 941 (range_one 940 lg00SegLow_940)
    (range_one 941 lg00SegLow_941)) (range_join 943 (range_one 942 lg00SegLow_942) (range_one 943
    lg00SegLow_943))))) (range_join 952 (range_join 948 (range_join 946 (range_join 945 (range_one
    944 lg00SegLow_944) (range_one 945 lg00SegLow_945)) (range_join 947 (range_one 946
    lg00SegLow_946) (range_one 947 lg00SegLow_947))) (range_join 950 (range_join 949 (range_one 948
    lg00SegLow_948) (range_one 949 lg00SegLow_949)) (range_join 951 (range_one 950 lg00SegLow_950)
    (range_one 951 lg00SegLow_951)))) (range_join 956 (range_join 954 (range_join 953 (range_one
    952 lg00SegLow_952) (range_one 953 lg00SegLow_953)) (range_join 955 (range_one 954
    lg00SegLow_954) (range_one 955 lg00SegLow_955))) (range_join 958 (range_join 957 (range_one 956
    lg00SegLow_956) (range_one 957 lg00SegLow_957)) (range_join 959 (range_one 958 lg00SegLow_958)
    (range_one 959 lg00SegLow_959))))))) (range_join 992 (range_join 976 (range_join 968
    (range_join 964 (range_join 962 (range_join 961 (range_one 960 lg00SegLow_960) (range_one 961
    lg00SegLow_961)) (range_join 963 (range_one 962 lg00SegLow_962) (range_one 963
    lg00SegLow_963))) (range_join 966 (range_join 965 (range_one 964 lg00SegLow_964) (range_one 965
    lg00SegLow_965)) (range_join 967 (range_one 966 lg00SegLow_966) (range_one 967
    lg00SegLow_967)))) (range_join 972 (range_join 970 (range_join 969 (range_one 968
    lg00SegLow_968) (range_one 969 lg00SegLow_969)) (range_join 971 (range_one 970 lg00SegLow_970)
    (range_one 971 lg00SegLow_971))) (range_join 974 (range_join 973 (range_one 972 lg00SegLow_972)
    (range_one 973 lg00SegLow_973)) (range_join 975 (range_one 974 lg00SegLow_974) (range_one 975
    lg00SegLow_975))))) (range_join 984 (range_join 980 (range_join 978 (range_join 977 (range_one
    976 lg00SegLow_976) (range_one 977 lg00SegLow_977)) (range_join 979 (range_one 978
    lg00SegLow_978) (range_one 979 lg00SegLow_979))) (range_join 982 (range_join 981 (range_one 980
    lg00SegLow_980) (range_one 981 lg00SegLow_981)) (range_join 983 (range_one 982 lg00SegLow_982)
    (range_one 983 lg00SegLow_983)))) (range_join 988 (range_join 986 (range_join 985 (range_one
    984 lg00SegLow_984) (range_one 985 lg00SegLow_985)) (range_join 987 (range_one 986
    lg00SegLow_986) (range_one 987 lg00SegLow_987))) (range_join 990 (range_join 989 (range_one 988
    lg00SegLow_988) (range_one 989 lg00SegLow_989)) (range_join 991 (range_one 990 lg00SegLow_990)
    (range_one 991 lg00SegLow_991)))))) (range_join 1008 (range_join 1000 (range_join 996
    (range_join 994 (range_join 993 (range_one 992 lg00SegLow_992) (range_one 993 lg00SegLow_993))
    (range_join 995 (range_one 994 lg00SegLow_994) (range_one 995 lg00SegLow_995))) (range_join 998
    (range_join 997 (range_one 996 lg00SegLow_996) (range_one 997 lg00SegLow_997)) (range_join 999
    (range_one 998 lg00SegLow_998) (range_one 999 lg00SegLow_999)))) (range_join 1004 (range_join
    1002 (range_join 1001 (range_one 1000 lg00SegLow_1000) (range_one 1001 lg00SegLow_1001))
    (range_join 1003 (range_one 1002 lg00SegLow_1002) (range_one 1003 lg00SegLow_1003)))
    (range_join 1006 (range_join 1005 (range_one 1004 lg00SegLow_1004) (range_one 1005
    lg00SegLow_1005)) (range_join 1007 (range_one 1006 lg00SegLow_1006) (range_one 1007
    lg00SegLow_1007))))) (range_join 1016 (range_join 1012 (range_join 1010 (range_join 1009
    (range_one 1008 lg00SegLow_1008) (range_one 1009 lg00SegLow_1009)) (range_join 1011 (range_one
    1010 lg00SegLow_1010) (range_one 1011 lg00SegLow_1011))) (range_join 1014 (range_join 1013
    (range_one 1012 lg00SegLow_1012) (range_one 1013 lg00SegLow_1013)) (range_join 1015 (range_one
    1014 lg00SegLow_1014) (range_one 1015 lg00SegLow_1015)))) (range_join 1020 (range_join 1018
    (range_join 1017 (range_one 1016 lg00SegLow_1016) (range_one 1017 lg00SegLow_1017)) (range_join
    1019 (range_one 1018 lg00SegLow_1018) (range_one 1019 lg00SegLow_1019))) (range_join 1022
    (range_join 1021 (range_one 1020 lg00SegLow_1020) (range_one 1021 lg00SegLow_1021)) (range_join
    1023 (range_one 1022 lg00SegLow_1022) (range_one 1023 lg00SegLow_1023))))))))

theorem lg00SegsOkLow_8 :
    ∀ j, 1024 ≤ j → j < 1152 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 1088 (range_join 1056 (range_join 1040 (range_join 1032 (range_join 1028 (range_join
    1026 (range_join 1025 (range_one 1024 lg00SegLow_1024) (range_one 1025 lg00SegLow_1025))
    (range_join 1027 (range_one 1026 lg00SegLow_1026) (range_one 1027 lg00SegLow_1027)))
    (range_join 1030 (range_join 1029 (range_one 1028 lg00SegLow_1028) (range_one 1029
    lg00SegLow_1029)) (range_join 1031 (range_one 1030 lg00SegLow_1030) (range_one 1031
    lg00SegLow_1031)))) (range_join 1036 (range_join 1034 (range_join 1033 (range_one 1032
    lg00SegLow_1032) (range_one 1033 lg00SegLow_1033)) (range_join 1035 (range_one 1034
    lg00SegLow_1034) (range_one 1035 lg00SegLow_1035))) (range_join 1038 (range_join 1037
    (range_one 1036 lg00SegLow_1036) (range_one 1037 lg00SegLow_1037)) (range_join 1039 (range_one
    1038 lg00SegLow_1038) (range_one 1039 lg00SegLow_1039))))) (range_join 1048 (range_join 1044
    (range_join 1042 (range_join 1041 (range_one 1040 lg00SegLow_1040) (range_one 1041
    lg00SegLow_1041)) (range_join 1043 (range_one 1042 lg00SegLow_1042) (range_one 1043
    lg00SegLow_1043))) (range_join 1046 (range_join 1045 (range_one 1044 lg00SegLow_1044)
    (range_one 1045 lg00SegLow_1045)) (range_join 1047 (range_one 1046 lg00SegLow_1046) (range_one
    1047 lg00SegLow_1047)))) (range_join 1052 (range_join 1050 (range_join 1049 (range_one 1048
    lg00SegLow_1048) (range_one 1049 lg00SegLow_1049)) (range_join 1051 (range_one 1050
    lg00SegLow_1050) (range_one 1051 lg00SegLow_1051))) (range_join 1054 (range_join 1053
    (range_one 1052 lg00SegLow_1052) (range_one 1053 lg00SegLow_1053)) (range_join 1055 (range_one
    1054 lg00SegLow_1054) (range_one 1055 lg00SegLow_1055)))))) (range_join 1072 (range_join 1064
    (range_join 1060 (range_join 1058 (range_join 1057 (range_one 1056 lg00SegLow_1056) (range_one
    1057 lg00SegLow_1057)) (range_join 1059 (range_one 1058 lg00SegLow_1058) (range_one 1059
    lg00SegLow_1059))) (range_join 1062 (range_join 1061 (range_one 1060 lg00SegLow_1060)
    (range_one 1061 lg00SegLow_1061)) (range_join 1063 (range_one 1062 lg00SegLow_1062) (range_one
    1063 lg00SegLow_1063)))) (range_join 1068 (range_join 1066 (range_join 1065 (range_one 1064
    lg00SegLow_1064) (range_one 1065 lg00SegLow_1065)) (range_join 1067 (range_one 1066
    lg00SegLow_1066) (range_one 1067 lg00SegLow_1067))) (range_join 1070 (range_join 1069
    (range_one 1068 lg00SegLow_1068) (range_one 1069 lg00SegLow_1069)) (range_join 1071 (range_one
    1070 lg00SegLow_1070) (range_one 1071 lg00SegLow_1071))))) (range_join 1080 (range_join 1076
    (range_join 1074 (range_join 1073 (range_one 1072 lg00SegLow_1072) (range_one 1073
    lg00SegLow_1073)) (range_join 1075 (range_one 1074 lg00SegLow_1074) (range_one 1075
    lg00SegLow_1075))) (range_join 1078 (range_join 1077 (range_one 1076 lg00SegLow_1076)
    (range_one 1077 lg00SegLow_1077)) (range_join 1079 (range_one 1078 lg00SegLow_1078) (range_one
    1079 lg00SegLow_1079)))) (range_join 1084 (range_join 1082 (range_join 1081 (range_one 1080
    lg00SegLow_1080) (range_one 1081 lg00SegLow_1081)) (range_join 1083 (range_one 1082
    lg00SegLow_1082) (range_one 1083 lg00SegLow_1083))) (range_join 1086 (range_join 1085
    (range_one 1084 lg00SegLow_1084) (range_one 1085 lg00SegLow_1085)) (range_join 1087 (range_one
    1086 lg00SegLow_1086) (range_one 1087 lg00SegLow_1087))))))) (range_join 1120 (range_join 1104
    (range_join 1096 (range_join 1092 (range_join 1090 (range_join 1089 (range_one 1088
    lg00SegLow_1088) (range_one 1089 lg00SegLow_1089)) (range_join 1091 (range_one 1090
    lg00SegLow_1090) (range_one 1091 lg00SegLow_1091))) (range_join 1094 (range_join 1093
    (range_one 1092 lg00SegLow_1092) (range_one 1093 lg00SegLow_1093)) (range_join 1095 (range_one
    1094 lg00SegLow_1094) (range_one 1095 lg00SegLow_1095)))) (range_join 1100 (range_join 1098
    (range_join 1097 (range_one 1096 lg00SegLow_1096) (range_one 1097 lg00SegLow_1097)) (range_join
    1099 (range_one 1098 lg00SegLow_1098) (range_one 1099 lg00SegLow_1099))) (range_join 1102
    (range_join 1101 (range_one 1100 lg00SegLow_1100) (range_one 1101 lg00SegLow_1101)) (range_join
    1103 (range_one 1102 lg00SegLow_1102) (range_one 1103 lg00SegLow_1103))))) (range_join 1112
    (range_join 1108 (range_join 1106 (range_join 1105 (range_one 1104 lg00SegLow_1104) (range_one
    1105 lg00SegLow_1105)) (range_join 1107 (range_one 1106 lg00SegLow_1106) (range_one 1107
    lg00SegLow_1107))) (range_join 1110 (range_join 1109 (range_one 1108 lg00SegLow_1108)
    (range_one 1109 lg00SegLow_1109)) (range_join 1111 (range_one 1110 lg00SegLow_1110) (range_one
    1111 lg00SegLow_1111)))) (range_join 1116 (range_join 1114 (range_join 1113 (range_one 1112
    lg00SegLow_1112) (range_one 1113 lg00SegLow_1113)) (range_join 1115 (range_one 1114
    lg00SegLow_1114) (range_one 1115 lg00SegLow_1115))) (range_join 1118 (range_join 1117
    (range_one 1116 lg00SegLow_1116) (range_one 1117 lg00SegLow_1117)) (range_join 1119 (range_one
    1118 lg00SegLow_1118) (range_one 1119 lg00SegLow_1119)))))) (range_join 1136 (range_join 1128
    (range_join 1124 (range_join 1122 (range_join 1121 (range_one 1120 lg00SegLow_1120) (range_one
    1121 lg00SegLow_1121)) (range_join 1123 (range_one 1122 lg00SegLow_1122) (range_one 1123
    lg00SegLow_1123))) (range_join 1126 (range_join 1125 (range_one 1124 lg00SegLow_1124)
    (range_one 1125 lg00SegLow_1125)) (range_join 1127 (range_one 1126 lg00SegLow_1126) (range_one
    1127 lg00SegLow_1127)))) (range_join 1132 (range_join 1130 (range_join 1129 (range_one 1128
    lg00SegLow_1128) (range_one 1129 lg00SegLow_1129)) (range_join 1131 (range_one 1130
    lg00SegLow_1130) (range_one 1131 lg00SegLow_1131))) (range_join 1134 (range_join 1133
    (range_one 1132 lg00SegLow_1132) (range_one 1133 lg00SegLow_1133)) (range_join 1135 (range_one
    1134 lg00SegLow_1134) (range_one 1135 lg00SegLow_1135))))) (range_join 1144 (range_join 1140
    (range_join 1138 (range_join 1137 (range_one 1136 lg00SegLow_1136) (range_one 1137
    lg00SegLow_1137)) (range_join 1139 (range_one 1138 lg00SegLow_1138) (range_one 1139
    lg00SegLow_1139))) (range_join 1142 (range_join 1141 (range_one 1140 lg00SegLow_1140)
    (range_one 1141 lg00SegLow_1141)) (range_join 1143 (range_one 1142 lg00SegLow_1142) (range_one
    1143 lg00SegLow_1143)))) (range_join 1148 (range_join 1146 (range_join 1145 (range_one 1144
    lg00SegLow_1144) (range_one 1145 lg00SegLow_1145)) (range_join 1147 (range_one 1146
    lg00SegLow_1146) (range_one 1147 lg00SegLow_1147))) (range_join 1150 (range_join 1149
    (range_one 1148 lg00SegLow_1148) (range_one 1149 lg00SegLow_1149)) (range_join 1151 (range_one
    1150 lg00SegLow_1150) (range_one 1151 lg00SegLow_1151))))))))

theorem lg00SegsOkLow_9 :
    ∀ j, 1152 ≤ j → j < 1163 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 1157 (range_join 1154 (range_join 1153 (range_one 1152 lg00SegLow_1152) (range_one
    1153 lg00SegLow_1153)) (range_join 1155 (range_one 1154 lg00SegLow_1154) (range_join 1156
    (range_one 1155 lg00SegLow_1155) (range_one 1156 lg00SegLow_1156)))) (range_join 1160
    (range_join 1158 (range_one 1157 lg00SegLow_1157) (range_join 1159 (range_one 1158
    lg00SegLow_1158) (range_one 1159 lg00SegLow_1159))) (range_join 1161 (range_one 1160
    lg00SegLow_1160) (range_join 1162 (range_one 1161 lg00SegLow_1161) (range_one 1162
    lg00SegLow_1162)))))

/-- Every segment of the cfgLow chain passes (the `hseg` of the landed assembly templates). -/
theorem lg00SegsAllLow :
    ∀ j < lg00CkptLow.segs.length, lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  fun j hj => forall_lt_of_range (range_join (P := fun j => lg00CkptLow.segOk 2 lg00Jet.prog.ops
    lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true) 640
    (range_join (P := fun j => lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true) 256 (range_join (P := fun j =>
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
    lg00Cert.piEnc j = true) 128 lg00SegsOkLow_0 lg00SegsOkLow_1) (range_join (P := fun j =>
    lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
    lg00Cert.piEnc j = true) 384 lg00SegsOkLow_2 (range_join (P := fun j => lg00CkptLow.segOk 2
    lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j =
    true) 512 lg00SegsOkLow_3 lg00SegsOkLow_4))) (range_join (P := fun j => lg00CkptLow.segOk 2
    lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j =
    true) 896 (range_join (P := fun j => lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb
    lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true) 768 lg00SegsOkLow_5
    lg00SegsOkLow_6) (range_join (P := fun j => lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb
    lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true) 1024 lg00SegsOkLow_7
    (range_join (P := fun j => lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true) 1152 lg00SegsOkLow_8
    lg00SegsOkLow_9)))) j ((by decide +kernel : lg00CkptLow.segs.length = 1163) ▸ hj)

theorem lg00ComposeLow :
    Slp.compose 2 lg00Jet.prog lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow
      lg00Cert.piEnc (torsionSlots 2 lg00Jet) = some ((torsionSlots 2 lg00Jet).map fun i =>
      (lg00CkptLow.slotPair lg00Cert.weight i).1) :=
  ComposeCkpt.compose_eq 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc
    lg00CkptLow lg00PlanLow lg00SegsAllLow lg00WantLow

end KAM.LG00Cert
