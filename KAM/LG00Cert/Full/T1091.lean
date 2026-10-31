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
public import KAM.LG00Cert.Full.Ckpt
public import KAM.LG00Cert.Full.T0
public import KAM.LG00Cert.Full.T10
public import KAM.LG00Cert.Full.T100
public import KAM.LG00Cert.Full.T1007
public import KAM.LG00Cert.Full.T1008
public import KAM.LG00Cert.Full.T1009
public import KAM.LG00Cert.Full.T101
public import KAM.LG00Cert.Full.T1010
public import KAM.LG00Cert.Full.T1011
public import KAM.LG00Cert.Full.T1012
public import KAM.LG00Cert.Full.T1013
public import KAM.LG00Cert.Full.T1014
public import KAM.LG00Cert.Full.T1015
public import KAM.LG00Cert.Full.T102
public import KAM.LG00Cert.Full.T1021
public import KAM.LG00Cert.Full.T1026
public import KAM.LG00Cert.Full.T103
public import KAM.LG00Cert.Full.T1031
public import KAM.LG00Cert.Full.T1036
public import KAM.LG00Cert.Full.T1037
public import KAM.LG00Cert.Full.T104
public import KAM.LG00Cert.Full.T1044
public import KAM.LG00Cert.Full.T1050
public import KAM.LG00Cert.Full.T1056
public import KAM.LG00Cert.Full.T106
public import KAM.LG00Cert.Full.T1063
public import KAM.LG00Cert.Full.T1070
public import KAM.LG00Cert.Full.T1071
public import KAM.LG00Cert.Full.T1077
public import KAM.LG00Cert.Full.T108
public import KAM.LG00Cert.Full.T1081
public import KAM.LG00Cert.Full.T1085
public import KAM.LG00Cert.Full.T1086
public import KAM.LG00Cert.Full.T1087
public import KAM.LG00Cert.Full.T1088
public import KAM.LG00Cert.Full.T1089
public import KAM.LG00Cert.Full.T109
public import KAM.LG00Cert.Full.T1090
public import KAM.LG00Cert.Full.T11
public import KAM.LG00Cert.Full.T111
public import KAM.LG00Cert.Full.T113
public import KAM.LG00Cert.Full.T114
public import KAM.LG00Cert.Full.T115
public import KAM.LG00Cert.Full.T117
public import KAM.LG00Cert.Full.T119
public import KAM.LG00Cert.Full.T121
public import KAM.LG00Cert.Full.T122
public import KAM.LG00Cert.Full.T123
public import KAM.LG00Cert.Full.T124
public import KAM.LG00Cert.Full.T125
public import KAM.LG00Cert.Full.T126
public import KAM.LG00Cert.Full.T127
public import KAM.LG00Cert.Full.T128
public import KAM.LG00Cert.Full.T129
public import KAM.LG00Cert.Full.T13
public import KAM.LG00Cert.Full.T130
public import KAM.LG00Cert.Full.T133
public import KAM.LG00Cert.Full.T134
public import KAM.LG00Cert.Full.T135
public import KAM.LG00Cert.Full.T136
public import KAM.LG00Cert.Full.T137
public import KAM.LG00Cert.Full.T138
public import KAM.LG00Cert.Full.T139
public import KAM.LG00Cert.Full.T14
public import KAM.LG00Cert.Full.T140
public import KAM.LG00Cert.Full.T141
public import KAM.LG00Cert.Full.T142
public import KAM.LG00Cert.Full.T143
public import KAM.LG00Cert.Full.T144
public import KAM.LG00Cert.Full.T145
public import KAM.LG00Cert.Full.T146
public import KAM.LG00Cert.Full.T147
public import KAM.LG00Cert.Full.T148
public import KAM.LG00Cert.Full.T149
public import KAM.LG00Cert.Full.T15
public import KAM.LG00Cert.Full.T150
public import KAM.LG00Cert.Full.T151
public import KAM.LG00Cert.Full.T152
public import KAM.LG00Cert.Full.T153
public import KAM.LG00Cert.Full.T154
public import KAM.LG00Cert.Full.T155
public import KAM.LG00Cert.Full.T156
public import KAM.LG00Cert.Full.T157
public import KAM.LG00Cert.Full.T158
public import KAM.LG00Cert.Full.T159
public import KAM.LG00Cert.Full.T16
public import KAM.LG00Cert.Full.T160
public import KAM.LG00Cert.Full.T161
public import KAM.LG00Cert.Full.T164
public import KAM.LG00Cert.Full.T165
public import KAM.LG00Cert.Full.T166
public import KAM.LG00Cert.Full.T167
public import KAM.LG00Cert.Full.T168
public import KAM.LG00Cert.Full.T169
public import KAM.LG00Cert.Full.T17
public import KAM.LG00Cert.Full.T170
public import KAM.LG00Cert.Full.T171
public import KAM.LG00Cert.Full.T172
public import KAM.LG00Cert.Full.T173
public import KAM.LG00Cert.Full.T175
public import KAM.LG00Cert.Full.T176
public import KAM.LG00Cert.Full.T178
public import KAM.LG00Cert.Full.T18
public import KAM.LG00Cert.Full.T183
public import KAM.LG00Cert.Full.T185
public import KAM.LG00Cert.Full.T186
public import KAM.LG00Cert.Full.T187
public import KAM.LG00Cert.Full.T188
public import KAM.LG00Cert.Full.T189
public import KAM.LG00Cert.Full.T191
public import KAM.LG00Cert.Full.T192
public import KAM.LG00Cert.Full.T193
public import KAM.LG00Cert.Full.T198
public import KAM.LG00Cert.Full.T204
public import KAM.LG00Cert.Full.T205
public import KAM.LG00Cert.Full.T21
public import KAM.LG00Cert.Full.T216
public import KAM.LG00Cert.Full.T217
public import KAM.LG00Cert.Full.T218
public import KAM.LG00Cert.Full.T22
public import KAM.LG00Cert.Full.T223
public import KAM.LG00Cert.Full.T228
public import KAM.LG00Cert.Full.T229
public import KAM.LG00Cert.Full.T23
public import KAM.LG00Cert.Full.T230
public import KAM.LG00Cert.Full.T235
public import KAM.LG00Cert.Full.T236
public import KAM.LG00Cert.Full.T237
public import KAM.LG00Cert.Full.T238
public import KAM.LG00Cert.Full.T239
public import KAM.LG00Cert.Full.T24
public import KAM.LG00Cert.Full.T240
public import KAM.LG00Cert.Full.T25
public import KAM.LG00Cert.Full.T250
public import KAM.LG00Cert.Full.T251
public import KAM.LG00Cert.Full.T252
public import KAM.LG00Cert.Full.T253
public import KAM.LG00Cert.Full.T254
public import KAM.LG00Cert.Full.T255
public import KAM.LG00Cert.Full.T256
public import KAM.LG00Cert.Full.T257
public import KAM.LG00Cert.Full.T258
public import KAM.LG00Cert.Full.T259
public import KAM.LG00Cert.Full.T260
public import KAM.LG00Cert.Full.T261
public import KAM.LG00Cert.Full.T271
public import KAM.LG00Cert.Full.T272
public import KAM.LG00Cert.Full.T273
public import KAM.LG00Cert.Full.T274
public import KAM.LG00Cert.Full.T276
public import KAM.LG00Cert.Full.T282
public import KAM.LG00Cert.Full.T288
public import KAM.LG00Cert.Full.T289
public import KAM.LG00Cert.Full.T299
public import KAM.LG00Cert.Full.T300
public import KAM.LG00Cert.Full.T301
public import KAM.LG00Cert.Full.T306
public import KAM.LG00Cert.Full.T311
public import KAM.LG00Cert.Full.T316
public import KAM.LG00Cert.Full.T317
public import KAM.LG00Cert.Full.T318
public import KAM.LG00Cert.Full.T322
public import KAM.LG00Cert.Full.T323
public import KAM.LG00Cert.Full.T328
public import KAM.LG00Cert.Full.T333
public import KAM.LG00Cert.Full.T334
public import KAM.LG00Cert.Full.T335
public import KAM.LG00Cert.Full.T336
public import KAM.LG00Cert.Full.T337
public import KAM.LG00Cert.Full.T338
public import KAM.LG00Cert.Full.T339
public import KAM.LG00Cert.Full.T340
public import KAM.LG00Cert.Full.T341
public import KAM.LG00Cert.Full.T342
public import KAM.LG00Cert.Full.T343
public import KAM.LG00Cert.Full.T344
public import KAM.LG00Cert.Full.T345
public import KAM.LG00Cert.Full.T346
public import KAM.LG00Cert.Full.T347
public import KAM.LG00Cert.Full.T348
public import KAM.LG00Cert.Full.T349
public import KAM.LG00Cert.Full.T35
public import KAM.LG00Cert.Full.T350
public import KAM.LG00Cert.Full.T351
public import KAM.LG00Cert.Full.T352
public import KAM.LG00Cert.Full.T353
public import KAM.LG00Cert.Full.T354
public import KAM.LG00Cert.Full.T355
public import KAM.LG00Cert.Full.T356
public import KAM.LG00Cert.Full.T357
public import KAM.LG00Cert.Full.T358
public import KAM.LG00Cert.Full.T36
public import KAM.LG00Cert.Full.T369
public import KAM.LG00Cert.Full.T37
public import KAM.LG00Cert.Full.T370
public import KAM.LG00Cert.Full.T371
public import KAM.LG00Cert.Full.T372
public import KAM.LG00Cert.Full.T373
public import KAM.LG00Cert.Full.T374
public import KAM.LG00Cert.Full.T375
public import KAM.LG00Cert.Full.T376
public import KAM.LG00Cert.Full.T377
public import KAM.LG00Cert.Full.T378
public import KAM.LG00Cert.Full.T379
public import KAM.LG00Cert.Full.T38
public import KAM.LG00Cert.Full.T380
public import KAM.LG00Cert.Full.T381
public import KAM.LG00Cert.Full.T39
public import KAM.LG00Cert.Full.T392
public import KAM.LG00Cert.Full.T393
public import KAM.LG00Cert.Full.T394
public import KAM.LG00Cert.Full.T395
public import KAM.LG00Cert.Full.T396
public import KAM.LG00Cert.Full.T397
public import KAM.LG00Cert.Full.T398
public import KAM.LG00Cert.Full.T399
public import KAM.LG00Cert.Full.T40
public import KAM.LG00Cert.Full.T400
public import KAM.LG00Cert.Full.T406
public import KAM.LG00Cert.Full.T411
public import KAM.LG00Cert.Full.T416
public import KAM.LG00Cert.Full.T422
public import KAM.LG00Cert.Full.T428
public import KAM.LG00Cert.Full.T429
public import KAM.LG00Cert.Full.T430
public import KAM.LG00Cert.Full.T435
public import KAM.LG00Cert.Full.T436
public import KAM.LG00Cert.Full.T441
public import KAM.LG00Cert.Full.T446
public import KAM.LG00Cert.Full.T447
public import KAM.LG00Cert.Full.T448
public import KAM.LG00Cert.Full.T449
public import KAM.LG00Cert.Full.T450
public import KAM.LG00Cert.Full.T451
public import KAM.LG00Cert.Full.T452
public import KAM.LG00Cert.Full.T453
public import KAM.LG00Cert.Full.T46
public import KAM.LG00Cert.Full.T464
public import KAM.LG00Cert.Full.T465
public import KAM.LG00Cert.Full.T466
public import KAM.LG00Cert.Full.T467
public import KAM.LG00Cert.Full.T468
public import KAM.LG00Cert.Full.T469
public import KAM.LG00Cert.Full.T475
public import KAM.LG00Cert.Full.T480
public import KAM.LG00Cert.Full.T486
public import KAM.LG00Cert.Full.T487
public import KAM.LG00Cert.Full.T492
public import KAM.LG00Cert.Full.T497
public import KAM.LG00Cert.Full.T498
public import KAM.LG00Cert.Full.T503
public import KAM.LG00Cert.Full.T508
public import KAM.LG00Cert.Full.T509
public import KAM.LG00Cert.Full.T513
public import KAM.LG00Cert.Full.T518
public import KAM.LG00Cert.Full.T52
public import KAM.LG00Cert.Full.T523
public import KAM.LG00Cert.Full.T524
public import KAM.LG00Cert.Full.T525
public import KAM.LG00Cert.Full.T526
public import KAM.LG00Cert.Full.T536
public import KAM.LG00Cert.Full.T537
public import KAM.LG00Cert.Full.T538
public import KAM.LG00Cert.Full.T539
public import KAM.LG00Cert.Full.T540
public import KAM.LG00Cert.Full.T541
public import KAM.LG00Cert.Full.T542
public import KAM.LG00Cert.Full.T543
public import KAM.LG00Cert.Full.T554
public import KAM.LG00Cert.Full.T555
public import KAM.LG00Cert.Full.T556
public import KAM.LG00Cert.Full.T557
public import KAM.LG00Cert.Full.T558
public import KAM.LG00Cert.Full.T559
public import KAM.LG00Cert.Full.T560
public import KAM.LG00Cert.Full.T561
public import KAM.LG00Cert.Full.T562
public import KAM.LG00Cert.Full.T563
public import KAM.LG00Cert.Full.T573
public import KAM.LG00Cert.Full.T574
public import KAM.LG00Cert.Full.T575
public import KAM.LG00Cert.Full.T576
public import KAM.LG00Cert.Full.T577
public import KAM.LG00Cert.Full.T578
public import KAM.LG00Cert.Full.T579
public import KAM.LG00Cert.Full.T58
public import KAM.LG00Cert.Full.T580
public import KAM.LG00Cert.Full.T581
public import KAM.LG00Cert.Full.T582
public import KAM.LG00Cert.Full.T583
public import KAM.LG00Cert.Full.T584
public import KAM.LG00Cert.Full.T585
public import KAM.LG00Cert.Full.T586
public import KAM.LG00Cert.Full.T587
public import KAM.LG00Cert.Full.T588
public import KAM.LG00Cert.Full.T589
public import KAM.LG00Cert.Full.T59
public import KAM.LG00Cert.Full.T590
public import KAM.LG00Cert.Full.T591
public import KAM.LG00Cert.Full.T592
public import KAM.LG00Cert.Full.T593
public import KAM.LG00Cert.Full.T594
public import KAM.LG00Cert.Full.T595
public import KAM.LG00Cert.Full.T596
public import KAM.LG00Cert.Full.T597
public import KAM.LG00Cert.Full.T598
public import KAM.LG00Cert.Full.T60
public import KAM.LG00Cert.Full.T609
public import KAM.LG00Cert.Full.T610
public import KAM.LG00Cert.Full.T611
public import KAM.LG00Cert.Full.T612
public import KAM.LG00Cert.Full.T613
public import KAM.LG00Cert.Full.T614
public import KAM.LG00Cert.Full.T615
public import KAM.LG00Cert.Full.T616
public import KAM.LG00Cert.Full.T617
public import KAM.LG00Cert.Full.T622
public import KAM.LG00Cert.Full.T627
public import KAM.LG00Cert.Full.T632
public import KAM.LG00Cert.Full.T633
public import KAM.LG00Cert.Full.T634
public import KAM.LG00Cert.Full.T635
public import KAM.LG00Cert.Full.T639
public import KAM.LG00Cert.Full.T64
public import KAM.LG00Cert.Full.T640
public import KAM.LG00Cert.Full.T65
public import KAM.LG00Cert.Full.T651
public import KAM.LG00Cert.Full.T652
public import KAM.LG00Cert.Full.T653
public import KAM.LG00Cert.Full.T654
public import KAM.LG00Cert.Full.T655
public import KAM.LG00Cert.Full.T656
public import KAM.LG00Cert.Full.T657
public import KAM.LG00Cert.Full.T658
public import KAM.LG00Cert.Full.T659
public import KAM.LG00Cert.Full.T660
public import KAM.LG00Cert.Full.T661
public import KAM.LG00Cert.Full.T662
public import KAM.LG00Cert.Full.T663
public import KAM.LG00Cert.Full.T664
public import KAM.LG00Cert.Full.T665
public import KAM.LG00Cert.Full.T666
public import KAM.LG00Cert.Full.T667
public import KAM.LG00Cert.Full.T668
public import KAM.LG00Cert.Full.T669
public import KAM.LG00Cert.Full.T670
public import KAM.LG00Cert.Full.T671
public import KAM.LG00Cert.Full.T672
public import KAM.LG00Cert.Full.T673
public import KAM.LG00Cert.Full.T674
public import KAM.LG00Cert.Full.T675
public import KAM.LG00Cert.Full.T676
public import KAM.LG00Cert.Full.T677
public import KAM.LG00Cert.Full.T678
public import KAM.LG00Cert.Full.T679
public import KAM.LG00Cert.Full.T680
public import KAM.LG00Cert.Full.T681
public import KAM.LG00Cert.Full.T682
public import KAM.LG00Cert.Full.T683
public import KAM.LG00Cert.Full.T684
public import KAM.LG00Cert.Full.T685
public import KAM.LG00Cert.Full.T686
public import KAM.LG00Cert.Full.T687
public import KAM.LG00Cert.Full.T688
public import KAM.LG00Cert.Full.T689
public import KAM.LG00Cert.Full.T690
public import KAM.LG00Cert.Full.T691
public import KAM.LG00Cert.Full.T692
public import KAM.LG00Cert.Full.T693
public import KAM.LG00Cert.Full.T7
public import KAM.LG00Cert.Full.T70
public import KAM.LG00Cert.Full.T704
public import KAM.LG00Cert.Full.T705
public import KAM.LG00Cert.Full.T706
public import KAM.LG00Cert.Full.T707
public import KAM.LG00Cert.Full.T708
public import KAM.LG00Cert.Full.T709
public import KAM.LG00Cert.Full.T710
public import KAM.LG00Cert.Full.T711
public import KAM.LG00Cert.Full.T712
public import KAM.LG00Cert.Full.T713
public import KAM.LG00Cert.Full.T719
public import KAM.LG00Cert.Full.T725
public import KAM.LG00Cert.Full.T731
public import KAM.LG00Cert.Full.T737
public import KAM.LG00Cert.Full.T738
public import KAM.LG00Cert.Full.T739
public import KAM.LG00Cert.Full.T740
public import KAM.LG00Cert.Full.T741
public import KAM.LG00Cert.Full.T742
public import KAM.LG00Cert.Full.T743
public import KAM.LG00Cert.Full.T744
public import KAM.LG00Cert.Full.T745
public import KAM.LG00Cert.Full.T746
public import KAM.LG00Cert.Full.T747
public import KAM.LG00Cert.Full.T748
public import KAM.LG00Cert.Full.T749
public import KAM.LG00Cert.Full.T75
public import KAM.LG00Cert.Full.T750
public import KAM.LG00Cert.Full.T751
public import KAM.LG00Cert.Full.T752
public import KAM.LG00Cert.Full.T753
public import KAM.LG00Cert.Full.T754
public import KAM.LG00Cert.Full.T76
public import KAM.LG00Cert.Full.T765
public import KAM.LG00Cert.Full.T766
public import KAM.LG00Cert.Full.T767
public import KAM.LG00Cert.Full.T768
public import KAM.LG00Cert.Full.T769
public import KAM.LG00Cert.Full.T77
public import KAM.LG00Cert.Full.T770
public import KAM.LG00Cert.Full.T771
public import KAM.LG00Cert.Full.T772
public import KAM.LG00Cert.Full.T773
public import KAM.LG00Cert.Full.T78
public import KAM.LG00Cert.Full.T784
public import KAM.LG00Cert.Full.T785
public import KAM.LG00Cert.Full.T786
public import KAM.LG00Cert.Full.T787
public import KAM.LG00Cert.Full.T788
public import KAM.LG00Cert.Full.T789
public import KAM.LG00Cert.Full.T79
public import KAM.LG00Cert.Full.T790
public import KAM.LG00Cert.Full.T791
public import KAM.LG00Cert.Full.T792
public import KAM.LG00Cert.Full.T797
public import KAM.LG00Cert.Full.T80
public import KAM.LG00Cert.Full.T802
public import KAM.LG00Cert.Full.T807
public import KAM.LG00Cert.Full.T808
public import KAM.LG00Cert.Full.T809
public import KAM.LG00Cert.Full.T81
public import KAM.LG00Cert.Full.T810
public import KAM.LG00Cert.Full.T815
public import KAM.LG00Cert.Full.T816
public import KAM.LG00Cert.Full.T817
public import KAM.LG00Cert.Full.T818
public import KAM.LG00Cert.Full.T819
public import KAM.LG00Cert.Full.T82
public import KAM.LG00Cert.Full.T820
public import KAM.LG00Cert.Full.T821
public import KAM.LG00Cert.Full.T822
public import KAM.LG00Cert.Full.T823
public import KAM.LG00Cert.Full.T824
public import KAM.LG00Cert.Full.T825
public import KAM.LG00Cert.Full.T826
public import KAM.LG00Cert.Full.T827
public import KAM.LG00Cert.Full.T828
public import KAM.LG00Cert.Full.T829
public import KAM.LG00Cert.Full.T83
public import KAM.LG00Cert.Full.T830
public import KAM.LG00Cert.Full.T831
public import KAM.LG00Cert.Full.T832
public import KAM.LG00Cert.Full.T833
public import KAM.LG00Cert.Full.T834
public import KAM.LG00Cert.Full.T835
public import KAM.LG00Cert.Full.T836
public import KAM.LG00Cert.Full.T837
public import KAM.LG00Cert.Full.T838
public import KAM.LG00Cert.Full.T839
public import KAM.LG00Cert.Full.T84
public import KAM.LG00Cert.Full.T840
public import KAM.LG00Cert.Full.T841
public import KAM.LG00Cert.Full.T842
public import KAM.LG00Cert.Full.T843
public import KAM.LG00Cert.Full.T844
public import KAM.LG00Cert.Full.T845
public import KAM.LG00Cert.Full.T846
public import KAM.LG00Cert.Full.T847
public import KAM.LG00Cert.Full.T848
public import KAM.LG00Cert.Full.T849
public import KAM.LG00Cert.Full.T85
public import KAM.LG00Cert.Full.T860
public import KAM.LG00Cert.Full.T861
public import KAM.LG00Cert.Full.T862
public import KAM.LG00Cert.Full.T863
public import KAM.LG00Cert.Full.T864
public import KAM.LG00Cert.Full.T865
public import KAM.LG00Cert.Full.T866
public import KAM.LG00Cert.Full.T867
public import KAM.LG00Cert.Full.T868
public import KAM.LG00Cert.Full.T869
public import KAM.LG00Cert.Full.T870
public import KAM.LG00Cert.Full.T871
public import KAM.LG00Cert.Full.T872
public import KAM.LG00Cert.Full.T873
public import KAM.LG00Cert.Full.T874
public import KAM.LG00Cert.Full.T875
public import KAM.LG00Cert.Full.T876
public import KAM.LG00Cert.Full.T877
public import KAM.LG00Cert.Full.T878
public import KAM.LG00Cert.Full.T879
public import KAM.LG00Cert.Full.T880
public import KAM.LG00Cert.Full.T881
public import KAM.LG00Cert.Full.T882
public import KAM.LG00Cert.Full.T883
public import KAM.LG00Cert.Full.T884
public import KAM.LG00Cert.Full.T885
public import KAM.LG00Cert.Full.T886
public import KAM.LG00Cert.Full.T887
public import KAM.LG00Cert.Full.T898
public import KAM.LG00Cert.Full.T899
public import KAM.LG00Cert.Full.T9
public import KAM.LG00Cert.Full.T900
public import KAM.LG00Cert.Full.T901
public import KAM.LG00Cert.Full.T902
public import KAM.LG00Cert.Full.T903
public import KAM.LG00Cert.Full.T904
public import KAM.LG00Cert.Full.T905
public import KAM.LG00Cert.Full.T906
public import KAM.LG00Cert.Full.T907
public import KAM.LG00Cert.Full.T913
public import KAM.LG00Cert.Full.T919
public import KAM.LG00Cert.Full.T925
public import KAM.LG00Cert.Full.T931
public import KAM.LG00Cert.Full.T937
public import KAM.LG00Cert.Full.T938
public import KAM.LG00Cert.Full.T939
public import KAM.LG00Cert.Full.T944
public import KAM.LG00Cert.Full.T945
public import KAM.LG00Cert.Full.T946
public import KAM.LG00Cert.Full.T947
public import KAM.LG00Cert.Full.T948
public import KAM.LG00Cert.Full.T949
public import KAM.LG00Cert.Full.T950
public import KAM.LG00Cert.Full.T951
public import KAM.LG00Cert.Full.T952
public import KAM.LG00Cert.Full.T953
public import KAM.LG00Cert.Full.T954
public import KAM.LG00Cert.Full.T955
public import KAM.LG00Cert.Full.T956
public import KAM.LG00Cert.Full.T957
public import KAM.LG00Cert.Full.T958
public import KAM.LG00Cert.Full.T959
public import KAM.LG00Cert.Full.T96
public import KAM.LG00Cert.Full.T960
public import KAM.LG00Cert.Full.T961
public import KAM.LG00Cert.Full.T962
public import KAM.LG00Cert.Full.T963
public import KAM.LG00Cert.Full.T964
public import KAM.LG00Cert.Full.T965
public import KAM.LG00Cert.Full.T966
public import KAM.LG00Cert.Full.T967
public import KAM.LG00Cert.Full.T968
public import KAM.LG00Cert.Full.T969
public import KAM.LG00Cert.Full.T97
public import KAM.LG00Cert.Full.T970
public import KAM.LG00Cert.Full.T971
public import KAM.LG00Cert.Full.T972
public import KAM.LG00Cert.Full.T973
public import KAM.LG00Cert.Full.T974
public import KAM.LG00Cert.Full.T975
public import KAM.LG00Cert.Full.T976
public import KAM.LG00Cert.Full.T977
public import KAM.LG00Cert.Full.T98
public import KAM.LG00Cert.Full.T988
public import KAM.LG00Cert.Full.T989
public import KAM.LG00Cert.Full.T99
public import KAM.LG00Cert.Full.T990
public import KAM.LG00Cert.Full.T991
public import KAM.LG00Cert.Full.T992
public import KAM.LG00Cert.Full.T993
public import KAM.LG00Cert.Full.T994
public import KAM.LG00Cert.Full.T995
public import KAM.LG00Cert.Full.T996
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Full stage, module 1091 (generated)

Pieces: Segs0 (assembly), Segs1 (assembly), Segs2 (assembly), Segs3 (assembly), Segs4 (assembly),
  Segs5 (assembly), SegsAll (assembly), Compose (assembly).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00SegsOkFull_0 :
    ∀ j, 0 ≤ j → j < 128 → lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true :=
  (range_join 64 (range_join 32 (range_join 16 (range_join 8 (range_join 4 (range_join 2
    (range_join 1 (range_one 0 lg00SegFull_0) (range_one 1 lg00SegFull_1)) (range_join 3 (range_one
    2 lg00SegFull_2) (range_one 3 lg00SegFull_3))) (range_join 6 (range_join 5 (range_one 4
    lg00SegFull_4) (range_one 5 lg00SegFull_5)) (range_join 7 (range_one 6 lg00SegFull_6)
    (range_one 7 lg00SegFull_7)))) (range_join 12 (range_join 10 (range_join 9 (range_one 8
    lg00SegFull_8) (range_one 9 lg00SegFull_9)) (range_join 11 (range_one 10 lg00SegFull_10)
    (range_one 11 lg00SegFull_11))) (range_join 14 (range_join 13 (range_one 12 lg00SegFull_12)
    (range_one 13 lg00SegFull_13)) (range_join 15 (range_one 14 lg00SegFull_14) (range_one 15
    lg00SegFull_15))))) (range_join 24 (range_join 20 (range_join 18 (range_join 17 (range_one 16
    lg00SegFull_16) (range_one 17 lg00SegFull_17)) (range_join 19 (range_one 18 lg00SegFull_18)
    (range_one 19 lg00SegFull_19))) (range_join 22 (range_join 21 (range_one 20 lg00SegFull_20)
    (range_one 21 lg00SegFull_21)) (range_join 23 (range_one 22 lg00SegFull_22) (range_one 23
    lg00SegFull_23)))) (range_join 28 (range_join 26 (range_join 25 (range_one 24 lg00SegFull_24)
    (range_one 25 lg00SegFull_25)) (range_join 27 (range_one 26 lg00SegFull_26) (range_one 27
    lg00SegFull_27))) (range_join 30 (range_join 29 (range_one 28 lg00SegFull_28) (range_one 29
    lg00SegFull_29)) (range_join 31 (range_one 30 lg00SegFull_30) (range_one 31
    lg00SegFull_31)))))) (range_join 48 (range_join 40 (range_join 36 (range_join 34 (range_join 33
    (range_one 32 lg00SegFull_32) (range_one 33 lg00SegFull_33)) (range_join 35 (range_one 34
    lg00SegFull_34) (range_one 35 lg00SegFull_35))) (range_join 38 (range_join 37 (range_one 36
    lg00SegFull_36) (range_one 37 lg00SegFull_37)) (range_join 39 (range_one 38 lg00SegFull_38)
    (range_one 39 lg00SegFull_39)))) (range_join 44 (range_join 42 (range_join 41 (range_one 40
    lg00SegFull_40) (range_one 41 lg00SegFull_41)) (range_join 43 (range_one 42 lg00SegFull_42)
    (range_one 43 lg00SegFull_43))) (range_join 46 (range_join 45 (range_one 44 lg00SegFull_44)
    (range_one 45 lg00SegFull_45)) (range_join 47 (range_one 46 lg00SegFull_46) (range_one 47
    lg00SegFull_47))))) (range_join 56 (range_join 52 (range_join 50 (range_join 49 (range_one 48
    lg00SegFull_48) (range_one 49 lg00SegFull_49)) (range_join 51 (range_one 50 lg00SegFull_50)
    (range_one 51 lg00SegFull_51))) (range_join 54 (range_join 53 (range_one 52 lg00SegFull_52)
    (range_one 53 lg00SegFull_53)) (range_join 55 (range_one 54 lg00SegFull_54) (range_one 55
    lg00SegFull_55)))) (range_join 60 (range_join 58 (range_join 57 (range_one 56 lg00SegFull_56)
    (range_one 57 lg00SegFull_57)) (range_join 59 (range_one 58 lg00SegFull_58) (range_one 59
    lg00SegFull_59))) (range_join 62 (range_join 61 (range_one 60 lg00SegFull_60) (range_one 61
    lg00SegFull_61)) (range_join 63 (range_one 62 lg00SegFull_62) (range_one 63
    lg00SegFull_63))))))) (range_join 96 (range_join 80 (range_join 72 (range_join 68 (range_join
    66 (range_join 65 (range_one 64 lg00SegFull_64) (range_one 65 lg00SegFull_65)) (range_join 67
    (range_one 66 lg00SegFull_66) (range_one 67 lg00SegFull_67))) (range_join 70 (range_join 69
    (range_one 68 lg00SegFull_68) (range_one 69 lg00SegFull_69)) (range_join 71 (range_one 70
    lg00SegFull_70) (range_one 71 lg00SegFull_71)))) (range_join 76 (range_join 74 (range_join 73
    (range_one 72 lg00SegFull_72) (range_one 73 lg00SegFull_73)) (range_join 75 (range_one 74
    lg00SegFull_74) (range_one 75 lg00SegFull_75))) (range_join 78 (range_join 77 (range_one 76
    lg00SegFull_76) (range_one 77 lg00SegFull_77)) (range_join 79 (range_one 78 lg00SegFull_78)
    (range_one 79 lg00SegFull_79))))) (range_join 88 (range_join 84 (range_join 82 (range_join 81
    (range_one 80 lg00SegFull_80) (range_one 81 lg00SegFull_81)) (range_join 83 (range_one 82
    lg00SegFull_82) (range_one 83 lg00SegFull_83))) (range_join 86 (range_join 85 (range_one 84
    lg00SegFull_84) (range_one 85 lg00SegFull_85)) (range_join 87 (range_one 86 lg00SegFull_86)
    (range_one 87 lg00SegFull_87)))) (range_join 92 (range_join 90 (range_join 89 (range_one 88
    lg00SegFull_88) (range_one 89 lg00SegFull_89)) (range_join 91 (range_one 90 lg00SegFull_90)
    (range_one 91 lg00SegFull_91))) (range_join 94 (range_join 93 (range_one 92 lg00SegFull_92)
    (range_one 93 lg00SegFull_93)) (range_join 95 (range_one 94 lg00SegFull_94) (range_one 95
    lg00SegFull_95)))))) (range_join 112 (range_join 104 (range_join 100 (range_join 98 (range_join
    97 (range_one 96 lg00SegFull_96) (range_one 97 lg00SegFull_97)) (range_join 99 (range_one 98
    lg00SegFull_98) (range_one 99 lg00SegFull_99))) (range_join 102 (range_join 101 (range_one 100
    lg00SegFull_100) (range_one 101 lg00SegFull_101)) (range_join 103 (range_one 102
    lg00SegFull_102) (range_one 103 lg00SegFull_103)))) (range_join 108 (range_join 106 (range_join
    105 (range_one 104 lg00SegFull_104) (range_one 105 lg00SegFull_105)) (range_join 107 (range_one
    106 lg00SegFull_106) (range_one 107 lg00SegFull_107))) (range_join 110 (range_join 109
    (range_one 108 lg00SegFull_108) (range_one 109 lg00SegFull_109)) (range_join 111 (range_one 110
    lg00SegFull_110) (range_one 111 lg00SegFull_111))))) (range_join 120 (range_join 116
    (range_join 114 (range_join 113 (range_one 112 lg00SegFull_112) (range_one 113
    lg00SegFull_113)) (range_join 115 (range_one 114 lg00SegFull_114) (range_one 115
    lg00SegFull_115))) (range_join 118 (range_join 117 (range_one 116 lg00SegFull_116) (range_one
    117 lg00SegFull_117)) (range_join 119 (range_one 118 lg00SegFull_118) (range_one 119
    lg00SegFull_119)))) (range_join 124 (range_join 122 (range_join 121 (range_one 120
    lg00SegFull_120) (range_one 121 lg00SegFull_121)) (range_join 123 (range_one 122
    lg00SegFull_122) (range_one 123 lg00SegFull_123))) (range_join 126 (range_join 125 (range_one
    124 lg00SegFull_124) (range_one 125 lg00SegFull_125)) (range_join 127 (range_one 126
    lg00SegFull_126) (range_one 127 lg00SegFull_127))))))))

theorem lg00SegsOkFull_1 :
    ∀ j, 128 ≤ j → j < 256 → lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true :=
  (range_join 192 (range_join 160 (range_join 144 (range_join 136 (range_join 132 (range_join 130
    (range_join 129 (range_one 128 lg00SegFull_128) (range_one 129 lg00SegFull_129)) (range_join
    131 (range_one 130 lg00SegFull_130) (range_one 131 lg00SegFull_131))) (range_join 134
    (range_join 133 (range_one 132 lg00SegFull_132) (range_one 133 lg00SegFull_133)) (range_join
    135 (range_one 134 lg00SegFull_134) (range_one 135 lg00SegFull_135)))) (range_join 140
    (range_join 138 (range_join 137 (range_one 136 lg00SegFull_136) (range_one 137
    lg00SegFull_137)) (range_join 139 (range_one 138 lg00SegFull_138) (range_one 139
    lg00SegFull_139))) (range_join 142 (range_join 141 (range_one 140 lg00SegFull_140) (range_one
    141 lg00SegFull_141)) (range_join 143 (range_one 142 lg00SegFull_142) (range_one 143
    lg00SegFull_143))))) (range_join 152 (range_join 148 (range_join 146 (range_join 145 (range_one
    144 lg00SegFull_144) (range_one 145 lg00SegFull_145)) (range_join 147 (range_one 146
    lg00SegFull_146) (range_one 147 lg00SegFull_147))) (range_join 150 (range_join 149 (range_one
    148 lg00SegFull_148) (range_one 149 lg00SegFull_149)) (range_join 151 (range_one 150
    lg00SegFull_150) (range_one 151 lg00SegFull_151)))) (range_join 156 (range_join 154 (range_join
    153 (range_one 152 lg00SegFull_152) (range_one 153 lg00SegFull_153)) (range_join 155 (range_one
    154 lg00SegFull_154) (range_one 155 lg00SegFull_155))) (range_join 158 (range_join 157
    (range_one 156 lg00SegFull_156) (range_one 157 lg00SegFull_157)) (range_join 159 (range_one 158
    lg00SegFull_158) (range_one 159 lg00SegFull_159)))))) (range_join 176 (range_join 168
    (range_join 164 (range_join 162 (range_join 161 (range_one 160 lg00SegFull_160) (range_one 161
    lg00SegFull_161)) (range_join 163 (range_one 162 lg00SegFull_162) (range_one 163
    lg00SegFull_163))) (range_join 166 (range_join 165 (range_one 164 lg00SegFull_164) (range_one
    165 lg00SegFull_165)) (range_join 167 (range_one 166 lg00SegFull_166) (range_one 167
    lg00SegFull_167)))) (range_join 172 (range_join 170 (range_join 169 (range_one 168
    lg00SegFull_168) (range_one 169 lg00SegFull_169)) (range_join 171 (range_one 170
    lg00SegFull_170) (range_one 171 lg00SegFull_171))) (range_join 174 (range_join 173 (range_one
    172 lg00SegFull_172) (range_one 173 lg00SegFull_173)) (range_join 175 (range_one 174
    lg00SegFull_174) (range_one 175 lg00SegFull_175))))) (range_join 184 (range_join 180
    (range_join 178 (range_join 177 (range_one 176 lg00SegFull_176) (range_one 177
    lg00SegFull_177)) (range_join 179 (range_one 178 lg00SegFull_178) (range_one 179
    lg00SegFull_179))) (range_join 182 (range_join 181 (range_one 180 lg00SegFull_180) (range_one
    181 lg00SegFull_181)) (range_join 183 (range_one 182 lg00SegFull_182) (range_one 183
    lg00SegFull_183)))) (range_join 188 (range_join 186 (range_join 185 (range_one 184
    lg00SegFull_184) (range_one 185 lg00SegFull_185)) (range_join 187 (range_one 186
    lg00SegFull_186) (range_one 187 lg00SegFull_187))) (range_join 190 (range_join 189 (range_one
    188 lg00SegFull_188) (range_one 189 lg00SegFull_189)) (range_join 191 (range_one 190
    lg00SegFull_190) (range_one 191 lg00SegFull_191))))))) (range_join 224 (range_join 208
    (range_join 200 (range_join 196 (range_join 194 (range_join 193 (range_one 192 lg00SegFull_192)
    (range_one 193 lg00SegFull_193)) (range_join 195 (range_one 194 lg00SegFull_194) (range_one 195
    lg00SegFull_195))) (range_join 198 (range_join 197 (range_one 196 lg00SegFull_196) (range_one
    197 lg00SegFull_197)) (range_join 199 (range_one 198 lg00SegFull_198) (range_one 199
    lg00SegFull_199)))) (range_join 204 (range_join 202 (range_join 201 (range_one 200
    lg00SegFull_200) (range_one 201 lg00SegFull_201)) (range_join 203 (range_one 202
    lg00SegFull_202) (range_one 203 lg00SegFull_203))) (range_join 206 (range_join 205 (range_one
    204 lg00SegFull_204) (range_one 205 lg00SegFull_205)) (range_join 207 (range_one 206
    lg00SegFull_206) (range_one 207 lg00SegFull_207))))) (range_join 216 (range_join 212
    (range_join 210 (range_join 209 (range_one 208 lg00SegFull_208) (range_one 209
    lg00SegFull_209)) (range_join 211 (range_one 210 lg00SegFull_210) (range_one 211
    lg00SegFull_211))) (range_join 214 (range_join 213 (range_one 212 lg00SegFull_212) (range_one
    213 lg00SegFull_213)) (range_join 215 (range_one 214 lg00SegFull_214) (range_one 215
    lg00SegFull_215)))) (range_join 220 (range_join 218 (range_join 217 (range_one 216
    lg00SegFull_216) (range_one 217 lg00SegFull_217)) (range_join 219 (range_one 218
    lg00SegFull_218) (range_one 219 lg00SegFull_219))) (range_join 222 (range_join 221 (range_one
    220 lg00SegFull_220) (range_one 221 lg00SegFull_221)) (range_join 223 (range_one 222
    lg00SegFull_222) (range_one 223 lg00SegFull_223)))))) (range_join 240 (range_join 232
    (range_join 228 (range_join 226 (range_join 225 (range_one 224 lg00SegFull_224) (range_one 225
    lg00SegFull_225)) (range_join 227 (range_one 226 lg00SegFull_226) (range_one 227
    lg00SegFull_227))) (range_join 230 (range_join 229 (range_one 228 lg00SegFull_228) (range_one
    229 lg00SegFull_229)) (range_join 231 (range_one 230 lg00SegFull_230) (range_one 231
    lg00SegFull_231)))) (range_join 236 (range_join 234 (range_join 233 (range_one 232
    lg00SegFull_232) (range_one 233 lg00SegFull_233)) (range_join 235 (range_one 234
    lg00SegFull_234) (range_one 235 lg00SegFull_235))) (range_join 238 (range_join 237 (range_one
    236 lg00SegFull_236) (range_one 237 lg00SegFull_237)) (range_join 239 (range_one 238
    lg00SegFull_238) (range_one 239 lg00SegFull_239))))) (range_join 248 (range_join 244
    (range_join 242 (range_join 241 (range_one 240 lg00SegFull_240) (range_one 241
    lg00SegFull_241)) (range_join 243 (range_one 242 lg00SegFull_242) (range_one 243
    lg00SegFull_243))) (range_join 246 (range_join 245 (range_one 244 lg00SegFull_244) (range_one
    245 lg00SegFull_245)) (range_join 247 (range_one 246 lg00SegFull_246) (range_one 247
    lg00SegFull_247)))) (range_join 252 (range_join 250 (range_join 249 (range_one 248
    lg00SegFull_248) (range_one 249 lg00SegFull_249)) (range_join 251 (range_one 250
    lg00SegFull_250) (range_one 251 lg00SegFull_251))) (range_join 254 (range_join 253 (range_one
    252 lg00SegFull_252) (range_one 253 lg00SegFull_253)) (range_join 255 (range_one 254
    lg00SegFull_254) (range_one 255 lg00SegFull_255))))))))

theorem lg00SegsOkFull_2 :
    ∀ j, 256 ≤ j → j < 384 → lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true :=
  (range_join 320 (range_join 288 (range_join 272 (range_join 264 (range_join 260 (range_join 258
    (range_join 257 (range_one 256 lg00SegFull_256) (range_one 257 lg00SegFull_257)) (range_join
    259 (range_one 258 lg00SegFull_258) (range_one 259 lg00SegFull_259))) (range_join 262
    (range_join 261 (range_one 260 lg00SegFull_260) (range_one 261 lg00SegFull_261)) (range_join
    263 (range_one 262 lg00SegFull_262) (range_one 263 lg00SegFull_263)))) (range_join 268
    (range_join 266 (range_join 265 (range_one 264 lg00SegFull_264) (range_one 265
    lg00SegFull_265)) (range_join 267 (range_one 266 lg00SegFull_266) (range_one 267
    lg00SegFull_267))) (range_join 270 (range_join 269 (range_one 268 lg00SegFull_268) (range_one
    269 lg00SegFull_269)) (range_join 271 (range_one 270 lg00SegFull_270) (range_one 271
    lg00SegFull_271))))) (range_join 280 (range_join 276 (range_join 274 (range_join 273 (range_one
    272 lg00SegFull_272) (range_one 273 lg00SegFull_273)) (range_join 275 (range_one 274
    lg00SegFull_274) (range_one 275 lg00SegFull_275))) (range_join 278 (range_join 277 (range_one
    276 lg00SegFull_276) (range_one 277 lg00SegFull_277)) (range_join 279 (range_one 278
    lg00SegFull_278) (range_one 279 lg00SegFull_279)))) (range_join 284 (range_join 282 (range_join
    281 (range_one 280 lg00SegFull_280) (range_one 281 lg00SegFull_281)) (range_join 283 (range_one
    282 lg00SegFull_282) (range_one 283 lg00SegFull_283))) (range_join 286 (range_join 285
    (range_one 284 lg00SegFull_284) (range_one 285 lg00SegFull_285)) (range_join 287 (range_one 286
    lg00SegFull_286) (range_one 287 lg00SegFull_287)))))) (range_join 304 (range_join 296
    (range_join 292 (range_join 290 (range_join 289 (range_one 288 lg00SegFull_288) (range_one 289
    lg00SegFull_289)) (range_join 291 (range_one 290 lg00SegFull_290) (range_one 291
    lg00SegFull_291))) (range_join 294 (range_join 293 (range_one 292 lg00SegFull_292) (range_one
    293 lg00SegFull_293)) (range_join 295 (range_one 294 lg00SegFull_294) (range_one 295
    lg00SegFull_295)))) (range_join 300 (range_join 298 (range_join 297 (range_one 296
    lg00SegFull_296) (range_one 297 lg00SegFull_297)) (range_join 299 (range_one 298
    lg00SegFull_298) (range_one 299 lg00SegFull_299))) (range_join 302 (range_join 301 (range_one
    300 lg00SegFull_300) (range_one 301 lg00SegFull_301)) (range_join 303 (range_one 302
    lg00SegFull_302) (range_one 303 lg00SegFull_303))))) (range_join 312 (range_join 308
    (range_join 306 (range_join 305 (range_one 304 lg00SegFull_304) (range_one 305
    lg00SegFull_305)) (range_join 307 (range_one 306 lg00SegFull_306) (range_one 307
    lg00SegFull_307))) (range_join 310 (range_join 309 (range_one 308 lg00SegFull_308) (range_one
    309 lg00SegFull_309)) (range_join 311 (range_one 310 lg00SegFull_310) (range_one 311
    lg00SegFull_311)))) (range_join 316 (range_join 314 (range_join 313 (range_one 312
    lg00SegFull_312) (range_one 313 lg00SegFull_313)) (range_join 315 (range_one 314
    lg00SegFull_314) (range_one 315 lg00SegFull_315))) (range_join 318 (range_join 317 (range_one
    316 lg00SegFull_316) (range_one 317 lg00SegFull_317)) (range_join 319 (range_one 318
    lg00SegFull_318) (range_one 319 lg00SegFull_319))))))) (range_join 352 (range_join 336
    (range_join 328 (range_join 324 (range_join 322 (range_join 321 (range_one 320 lg00SegFull_320)
    (range_one 321 lg00SegFull_321)) (range_join 323 (range_one 322 lg00SegFull_322) (range_one 323
    lg00SegFull_323))) (range_join 326 (range_join 325 (range_one 324 lg00SegFull_324) (range_one
    325 lg00SegFull_325)) (range_join 327 (range_one 326 lg00SegFull_326) (range_one 327
    lg00SegFull_327)))) (range_join 332 (range_join 330 (range_join 329 (range_one 328
    lg00SegFull_328) (range_one 329 lg00SegFull_329)) (range_join 331 (range_one 330
    lg00SegFull_330) (range_one 331 lg00SegFull_331))) (range_join 334 (range_join 333 (range_one
    332 lg00SegFull_332) (range_one 333 lg00SegFull_333)) (range_join 335 (range_one 334
    lg00SegFull_334) (range_one 335 lg00SegFull_335))))) (range_join 344 (range_join 340
    (range_join 338 (range_join 337 (range_one 336 lg00SegFull_336) (range_one 337
    lg00SegFull_337)) (range_join 339 (range_one 338 lg00SegFull_338) (range_one 339
    lg00SegFull_339))) (range_join 342 (range_join 341 (range_one 340 lg00SegFull_340) (range_one
    341 lg00SegFull_341)) (range_join 343 (range_one 342 lg00SegFull_342) (range_one 343
    lg00SegFull_343)))) (range_join 348 (range_join 346 (range_join 345 (range_one 344
    lg00SegFull_344) (range_one 345 lg00SegFull_345)) (range_join 347 (range_one 346
    lg00SegFull_346) (range_one 347 lg00SegFull_347))) (range_join 350 (range_join 349 (range_one
    348 lg00SegFull_348) (range_one 349 lg00SegFull_349)) (range_join 351 (range_one 350
    lg00SegFull_350) (range_one 351 lg00SegFull_351)))))) (range_join 368 (range_join 360
    (range_join 356 (range_join 354 (range_join 353 (range_one 352 lg00SegFull_352) (range_one 353
    lg00SegFull_353)) (range_join 355 (range_one 354 lg00SegFull_354) (range_one 355
    lg00SegFull_355))) (range_join 358 (range_join 357 (range_one 356 lg00SegFull_356) (range_one
    357 lg00SegFull_357)) (range_join 359 (range_one 358 lg00SegFull_358) (range_one 359
    lg00SegFull_359)))) (range_join 364 (range_join 362 (range_join 361 (range_one 360
    lg00SegFull_360) (range_one 361 lg00SegFull_361)) (range_join 363 (range_one 362
    lg00SegFull_362) (range_one 363 lg00SegFull_363))) (range_join 366 (range_join 365 (range_one
    364 lg00SegFull_364) (range_one 365 lg00SegFull_365)) (range_join 367 (range_one 366
    lg00SegFull_366) (range_one 367 lg00SegFull_367))))) (range_join 376 (range_join 372
    (range_join 370 (range_join 369 (range_one 368 lg00SegFull_368) (range_one 369
    lg00SegFull_369)) (range_join 371 (range_one 370 lg00SegFull_370) (range_one 371
    lg00SegFull_371))) (range_join 374 (range_join 373 (range_one 372 lg00SegFull_372) (range_one
    373 lg00SegFull_373)) (range_join 375 (range_one 374 lg00SegFull_374) (range_one 375
    lg00SegFull_375)))) (range_join 380 (range_join 378 (range_join 377 (range_one 376
    lg00SegFull_376) (range_one 377 lg00SegFull_377)) (range_join 379 (range_one 378
    lg00SegFull_378) (range_one 379 lg00SegFull_379))) (range_join 382 (range_join 381 (range_one
    380 lg00SegFull_380) (range_one 381 lg00SegFull_381)) (range_join 383 (range_one 382
    lg00SegFull_382) (range_one 383 lg00SegFull_383))))))))

theorem lg00SegsOkFull_3 :
    ∀ j, 384 ≤ j → j < 512 → lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true :=
  (range_join 448 (range_join 416 (range_join 400 (range_join 392 (range_join 388 (range_join 386
    (range_join 385 (range_one 384 lg00SegFull_384) (range_one 385 lg00SegFull_385)) (range_join
    387 (range_one 386 lg00SegFull_386) (range_one 387 lg00SegFull_387))) (range_join 390
    (range_join 389 (range_one 388 lg00SegFull_388) (range_one 389 lg00SegFull_389)) (range_join
    391 (range_one 390 lg00SegFull_390) (range_one 391 lg00SegFull_391)))) (range_join 396
    (range_join 394 (range_join 393 (range_one 392 lg00SegFull_392) (range_one 393
    lg00SegFull_393)) (range_join 395 (range_one 394 lg00SegFull_394) (range_one 395
    lg00SegFull_395))) (range_join 398 (range_join 397 (range_one 396 lg00SegFull_396) (range_one
    397 lg00SegFull_397)) (range_join 399 (range_one 398 lg00SegFull_398) (range_one 399
    lg00SegFull_399))))) (range_join 408 (range_join 404 (range_join 402 (range_join 401 (range_one
    400 lg00SegFull_400) (range_one 401 lg00SegFull_401)) (range_join 403 (range_one 402
    lg00SegFull_402) (range_one 403 lg00SegFull_403))) (range_join 406 (range_join 405 (range_one
    404 lg00SegFull_404) (range_one 405 lg00SegFull_405)) (range_join 407 (range_one 406
    lg00SegFull_406) (range_one 407 lg00SegFull_407)))) (range_join 412 (range_join 410 (range_join
    409 (range_one 408 lg00SegFull_408) (range_one 409 lg00SegFull_409)) (range_join 411 (range_one
    410 lg00SegFull_410) (range_one 411 lg00SegFull_411))) (range_join 414 (range_join 413
    (range_one 412 lg00SegFull_412) (range_one 413 lg00SegFull_413)) (range_join 415 (range_one 414
    lg00SegFull_414) (range_one 415 lg00SegFull_415)))))) (range_join 432 (range_join 424
    (range_join 420 (range_join 418 (range_join 417 (range_one 416 lg00SegFull_416) (range_one 417
    lg00SegFull_417)) (range_join 419 (range_one 418 lg00SegFull_418) (range_one 419
    lg00SegFull_419))) (range_join 422 (range_join 421 (range_one 420 lg00SegFull_420) (range_one
    421 lg00SegFull_421)) (range_join 423 (range_one 422 lg00SegFull_422) (range_one 423
    lg00SegFull_423)))) (range_join 428 (range_join 426 (range_join 425 (range_one 424
    lg00SegFull_424) (range_one 425 lg00SegFull_425)) (range_join 427 (range_one 426
    lg00SegFull_426) (range_one 427 lg00SegFull_427))) (range_join 430 (range_join 429 (range_one
    428 lg00SegFull_428) (range_one 429 lg00SegFull_429)) (range_join 431 (range_one 430
    lg00SegFull_430) (range_one 431 lg00SegFull_431))))) (range_join 440 (range_join 436
    (range_join 434 (range_join 433 (range_one 432 lg00SegFull_432) (range_one 433
    lg00SegFull_433)) (range_join 435 (range_one 434 lg00SegFull_434) (range_one 435
    lg00SegFull_435))) (range_join 438 (range_join 437 (range_one 436 lg00SegFull_436) (range_one
    437 lg00SegFull_437)) (range_join 439 (range_one 438 lg00SegFull_438) (range_one 439
    lg00SegFull_439)))) (range_join 444 (range_join 442 (range_join 441 (range_one 440
    lg00SegFull_440) (range_one 441 lg00SegFull_441)) (range_join 443 (range_one 442
    lg00SegFull_442) (range_one 443 lg00SegFull_443))) (range_join 446 (range_join 445 (range_one
    444 lg00SegFull_444) (range_one 445 lg00SegFull_445)) (range_join 447 (range_one 446
    lg00SegFull_446) (range_one 447 lg00SegFull_447))))))) (range_join 480 (range_join 464
    (range_join 456 (range_join 452 (range_join 450 (range_join 449 (range_one 448 lg00SegFull_448)
    (range_one 449 lg00SegFull_449)) (range_join 451 (range_one 450 lg00SegFull_450) (range_one 451
    lg00SegFull_451))) (range_join 454 (range_join 453 (range_one 452 lg00SegFull_452) (range_one
    453 lg00SegFull_453)) (range_join 455 (range_one 454 lg00SegFull_454) (range_one 455
    lg00SegFull_455)))) (range_join 460 (range_join 458 (range_join 457 (range_one 456
    lg00SegFull_456) (range_one 457 lg00SegFull_457)) (range_join 459 (range_one 458
    lg00SegFull_458) (range_one 459 lg00SegFull_459))) (range_join 462 (range_join 461 (range_one
    460 lg00SegFull_460) (range_one 461 lg00SegFull_461)) (range_join 463 (range_one 462
    lg00SegFull_462) (range_one 463 lg00SegFull_463))))) (range_join 472 (range_join 468
    (range_join 466 (range_join 465 (range_one 464 lg00SegFull_464) (range_one 465
    lg00SegFull_465)) (range_join 467 (range_one 466 lg00SegFull_466) (range_one 467
    lg00SegFull_467))) (range_join 470 (range_join 469 (range_one 468 lg00SegFull_468) (range_one
    469 lg00SegFull_469)) (range_join 471 (range_one 470 lg00SegFull_470) (range_one 471
    lg00SegFull_471)))) (range_join 476 (range_join 474 (range_join 473 (range_one 472
    lg00SegFull_472) (range_one 473 lg00SegFull_473)) (range_join 475 (range_one 474
    lg00SegFull_474) (range_one 475 lg00SegFull_475))) (range_join 478 (range_join 477 (range_one
    476 lg00SegFull_476) (range_one 477 lg00SegFull_477)) (range_join 479 (range_one 478
    lg00SegFull_478) (range_one 479 lg00SegFull_479)))))) (range_join 496 (range_join 488
    (range_join 484 (range_join 482 (range_join 481 (range_one 480 lg00SegFull_480) (range_one 481
    lg00SegFull_481)) (range_join 483 (range_one 482 lg00SegFull_482) (range_one 483
    lg00SegFull_483))) (range_join 486 (range_join 485 (range_one 484 lg00SegFull_484) (range_one
    485 lg00SegFull_485)) (range_join 487 (range_one 486 lg00SegFull_486) (range_one 487
    lg00SegFull_487)))) (range_join 492 (range_join 490 (range_join 489 (range_one 488
    lg00SegFull_488) (range_one 489 lg00SegFull_489)) (range_join 491 (range_one 490
    lg00SegFull_490) (range_one 491 lg00SegFull_491))) (range_join 494 (range_join 493 (range_one
    492 lg00SegFull_492) (range_one 493 lg00SegFull_493)) (range_join 495 (range_one 494
    lg00SegFull_494) (range_one 495 lg00SegFull_495))))) (range_join 504 (range_join 500
    (range_join 498 (range_join 497 (range_one 496 lg00SegFull_496) (range_one 497
    lg00SegFull_497)) (range_join 499 (range_one 498 lg00SegFull_498) (range_one 499
    lg00SegFull_499))) (range_join 502 (range_join 501 (range_one 500 lg00SegFull_500) (range_one
    501 lg00SegFull_501)) (range_join 503 (range_one 502 lg00SegFull_502) (range_one 503
    lg00SegFull_503)))) (range_join 508 (range_join 506 (range_join 505 (range_one 504
    lg00SegFull_504) (range_one 505 lg00SegFull_505)) (range_join 507 (range_one 506
    lg00SegFull_506) (range_one 507 lg00SegFull_507))) (range_join 510 (range_join 509 (range_one
    508 lg00SegFull_508) (range_one 509 lg00SegFull_509)) (range_join 511 (range_one 510
    lg00SegFull_510) (range_one 511 lg00SegFull_511))))))))

theorem lg00SegsOkFull_4 :
    ∀ j, 512 ≤ j → j < 640 → lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true :=
  (range_join 576 (range_join 544 (range_join 528 (range_join 520 (range_join 516 (range_join 514
    (range_join 513 (range_one 512 lg00SegFull_512) (range_one 513 lg00SegFull_513)) (range_join
    515 (range_one 514 lg00SegFull_514) (range_one 515 lg00SegFull_515))) (range_join 518
    (range_join 517 (range_one 516 lg00SegFull_516) (range_one 517 lg00SegFull_517)) (range_join
    519 (range_one 518 lg00SegFull_518) (range_one 519 lg00SegFull_519)))) (range_join 524
    (range_join 522 (range_join 521 (range_one 520 lg00SegFull_520) (range_one 521
    lg00SegFull_521)) (range_join 523 (range_one 522 lg00SegFull_522) (range_one 523
    lg00SegFull_523))) (range_join 526 (range_join 525 (range_one 524 lg00SegFull_524) (range_one
    525 lg00SegFull_525)) (range_join 527 (range_one 526 lg00SegFull_526) (range_one 527
    lg00SegFull_527))))) (range_join 536 (range_join 532 (range_join 530 (range_join 529 (range_one
    528 lg00SegFull_528) (range_one 529 lg00SegFull_529)) (range_join 531 (range_one 530
    lg00SegFull_530) (range_one 531 lg00SegFull_531))) (range_join 534 (range_join 533 (range_one
    532 lg00SegFull_532) (range_one 533 lg00SegFull_533)) (range_join 535 (range_one 534
    lg00SegFull_534) (range_one 535 lg00SegFull_535)))) (range_join 540 (range_join 538 (range_join
    537 (range_one 536 lg00SegFull_536) (range_one 537 lg00SegFull_537)) (range_join 539 (range_one
    538 lg00SegFull_538) (range_one 539 lg00SegFull_539))) (range_join 542 (range_join 541
    (range_one 540 lg00SegFull_540) (range_one 541 lg00SegFull_541)) (range_join 543 (range_one 542
    lg00SegFull_542) (range_one 543 lg00SegFull_543)))))) (range_join 560 (range_join 552
    (range_join 548 (range_join 546 (range_join 545 (range_one 544 lg00SegFull_544) (range_one 545
    lg00SegFull_545)) (range_join 547 (range_one 546 lg00SegFull_546) (range_one 547
    lg00SegFull_547))) (range_join 550 (range_join 549 (range_one 548 lg00SegFull_548) (range_one
    549 lg00SegFull_549)) (range_join 551 (range_one 550 lg00SegFull_550) (range_one 551
    lg00SegFull_551)))) (range_join 556 (range_join 554 (range_join 553 (range_one 552
    lg00SegFull_552) (range_one 553 lg00SegFull_553)) (range_join 555 (range_one 554
    lg00SegFull_554) (range_one 555 lg00SegFull_555))) (range_join 558 (range_join 557 (range_one
    556 lg00SegFull_556) (range_one 557 lg00SegFull_557)) (range_join 559 (range_one 558
    lg00SegFull_558) (range_one 559 lg00SegFull_559))))) (range_join 568 (range_join 564
    (range_join 562 (range_join 561 (range_one 560 lg00SegFull_560) (range_one 561
    lg00SegFull_561)) (range_join 563 (range_one 562 lg00SegFull_562) (range_one 563
    lg00SegFull_563))) (range_join 566 (range_join 565 (range_one 564 lg00SegFull_564) (range_one
    565 lg00SegFull_565)) (range_join 567 (range_one 566 lg00SegFull_566) (range_one 567
    lg00SegFull_567)))) (range_join 572 (range_join 570 (range_join 569 (range_one 568
    lg00SegFull_568) (range_one 569 lg00SegFull_569)) (range_join 571 (range_one 570
    lg00SegFull_570) (range_one 571 lg00SegFull_571))) (range_join 574 (range_join 573 (range_one
    572 lg00SegFull_572) (range_one 573 lg00SegFull_573)) (range_join 575 (range_one 574
    lg00SegFull_574) (range_one 575 lg00SegFull_575))))))) (range_join 608 (range_join 592
    (range_join 584 (range_join 580 (range_join 578 (range_join 577 (range_one 576 lg00SegFull_576)
    (range_one 577 lg00SegFull_577)) (range_join 579 (range_one 578 lg00SegFull_578) (range_one 579
    lg00SegFull_579))) (range_join 582 (range_join 581 (range_one 580 lg00SegFull_580) (range_one
    581 lg00SegFull_581)) (range_join 583 (range_one 582 lg00SegFull_582) (range_one 583
    lg00SegFull_583)))) (range_join 588 (range_join 586 (range_join 585 (range_one 584
    lg00SegFull_584) (range_one 585 lg00SegFull_585)) (range_join 587 (range_one 586
    lg00SegFull_586) (range_one 587 lg00SegFull_587))) (range_join 590 (range_join 589 (range_one
    588 lg00SegFull_588) (range_one 589 lg00SegFull_589)) (range_join 591 (range_one 590
    lg00SegFull_590) (range_one 591 lg00SegFull_591))))) (range_join 600 (range_join 596
    (range_join 594 (range_join 593 (range_one 592 lg00SegFull_592) (range_one 593
    lg00SegFull_593)) (range_join 595 (range_one 594 lg00SegFull_594) (range_one 595
    lg00SegFull_595))) (range_join 598 (range_join 597 (range_one 596 lg00SegFull_596) (range_one
    597 lg00SegFull_597)) (range_join 599 (range_one 598 lg00SegFull_598) (range_one 599
    lg00SegFull_599)))) (range_join 604 (range_join 602 (range_join 601 (range_one 600
    lg00SegFull_600) (range_one 601 lg00SegFull_601)) (range_join 603 (range_one 602
    lg00SegFull_602) (range_one 603 lg00SegFull_603))) (range_join 606 (range_join 605 (range_one
    604 lg00SegFull_604) (range_one 605 lg00SegFull_605)) (range_join 607 (range_one 606
    lg00SegFull_606) (range_one 607 lg00SegFull_607)))))) (range_join 624 (range_join 616
    (range_join 612 (range_join 610 (range_join 609 (range_one 608 lg00SegFull_608) (range_one 609
    lg00SegFull_609)) (range_join 611 (range_one 610 lg00SegFull_610) (range_one 611
    lg00SegFull_611))) (range_join 614 (range_join 613 (range_one 612 lg00SegFull_612) (range_one
    613 lg00SegFull_613)) (range_join 615 (range_one 614 lg00SegFull_614) (range_one 615
    lg00SegFull_615)))) (range_join 620 (range_join 618 (range_join 617 (range_one 616
    lg00SegFull_616) (range_one 617 lg00SegFull_617)) (range_join 619 (range_one 618
    lg00SegFull_618) (range_one 619 lg00SegFull_619))) (range_join 622 (range_join 621 (range_one
    620 lg00SegFull_620) (range_one 621 lg00SegFull_621)) (range_join 623 (range_one 622
    lg00SegFull_622) (range_one 623 lg00SegFull_623))))) (range_join 632 (range_join 628
    (range_join 626 (range_join 625 (range_one 624 lg00SegFull_624) (range_one 625
    lg00SegFull_625)) (range_join 627 (range_one 626 lg00SegFull_626) (range_one 627
    lg00SegFull_627))) (range_join 630 (range_join 629 (range_one 628 lg00SegFull_628) (range_one
    629 lg00SegFull_629)) (range_join 631 (range_one 630 lg00SegFull_630) (range_one 631
    lg00SegFull_631)))) (range_join 636 (range_join 634 (range_join 633 (range_one 632
    lg00SegFull_632) (range_one 633 lg00SegFull_633)) (range_join 635 (range_one 634
    lg00SegFull_634) (range_one 635 lg00SegFull_635))) (range_join 638 (range_join 637 (range_one
    636 lg00SegFull_636) (range_one 637 lg00SegFull_637)) (range_join 639 (range_one 638
    lg00SegFull_638) (range_one 639 lg00SegFull_639))))))))

theorem lg00SegsOkFull_5 :
    ∀ j, 640 ≤ j → j < 671 → lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true :=
  (range_join 655 (range_join 647 (range_join 643 (range_join 641 (range_one 640 lg00SegFull_640)
    (range_join 642 (range_one 641 lg00SegFull_641) (range_one 642 lg00SegFull_642))) (range_join
    645 (range_join 644 (range_one 643 lg00SegFull_643) (range_one 644 lg00SegFull_644))
    (range_join 646 (range_one 645 lg00SegFull_645) (range_one 646 lg00SegFull_646)))) (range_join
    651 (range_join 649 (range_join 648 (range_one 647 lg00SegFull_647) (range_one 648
    lg00SegFull_648)) (range_join 650 (range_one 649 lg00SegFull_649) (range_one 650
    lg00SegFull_650))) (range_join 653 (range_join 652 (range_one 651 lg00SegFull_651) (range_one
    652 lg00SegFull_652)) (range_join 654 (range_one 653 lg00SegFull_653) (range_one 654
    lg00SegFull_654))))) (range_join 663 (range_join 659 (range_join 657 (range_join 656 (range_one
    655 lg00SegFull_655) (range_one 656 lg00SegFull_656)) (range_join 658 (range_one 657
    lg00SegFull_657) (range_one 658 lg00SegFull_658))) (range_join 661 (range_join 660 (range_one
    659 lg00SegFull_659) (range_one 660 lg00SegFull_660)) (range_join 662 (range_one 661
    lg00SegFull_661) (range_one 662 lg00SegFull_662)))) (range_join 667 (range_join 665 (range_join
    664 (range_one 663 lg00SegFull_663) (range_one 664 lg00SegFull_664)) (range_join 666 (range_one
    665 lg00SegFull_665) (range_one 666 lg00SegFull_666))) (range_join 669 (range_join 668
    (range_one 667 lg00SegFull_667) (range_one 668 lg00SegFull_668)) (range_join 670 (range_one 669
    lg00SegFull_669) (range_one 670 lg00SegFull_670))))))

/-- Every segment of the cfgFull chain passes (the `hseg` of the landed assembly templates). -/
theorem lg00SegsAllFull :
    ∀ j < lg00CkptFull.segs.length, lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true :=
  fun j hj => forall_lt_of_range (range_join (P := fun j => lg00CkptFull.segOk 2 lg00Jet.prog.ops
    lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true) 384
    (range_join (P := fun j => lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
    lg00Cert.weight lg00Cert.cfgFull lg00Cert.piEnc j = true) 128 lg00SegsOkFull_0 (range_join (P
    := fun j => lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
    lg00Cert.cfgFull lg00Cert.piEnc j = true) 256 lg00SegsOkFull_1 lg00SegsOkFull_2)) (range_join
    (P := fun j => lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
    lg00Cert.cfgFull lg00Cert.piEnc j = true) 512 lg00SegsOkFull_3 (range_join (P := fun j =>
    lg00CkptFull.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight
    lg00Cert.cfgFull lg00Cert.piEnc j = true) 640 lg00SegsOkFull_4 lg00SegsOkFull_5))) j
    ((by decide +kernel : lg00CkptFull.segs.length = 671) ▸ hj)

theorem lg00ComposeFull :
    Slp.compose 2 lg00Jet.prog lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull
      lg00Cert.piEnc (d1Slots 2 lg00Jet) = some ((d1Slots 2 lg00Jet).map fun i =>
      (lg00CkptFull.slotPair lg00Cert.weight i).1) :=
  ComposeCkpt.compose_eq 2 lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.cfgFull
    lg00Cert.piEnc lg00CkptFull lg00PlanFull lg00SegsAllFull lg00WantFull

end KAM.LG00Cert
