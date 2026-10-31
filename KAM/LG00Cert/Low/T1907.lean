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
public import KAM.LG00Cert.Kernel.PlanSplit
public import KAM.LG00Cert.Kernel.SegFast
public import KAM.LG00Cert.Kernel.WitMemo
public import KAM.LG00Cert.Low.Ckpt
public import KAM.LG00Cert.Low.T0
public import KAM.LG00Cert.Low.T10
public import KAM.LG00Cert.Low.T100
public import KAM.LG00Cert.Low.T1000
public import KAM.LG00Cert.Low.T1001
public import KAM.LG00Cert.Low.T1002
public import KAM.LG00Cert.Low.T1003
public import KAM.LG00Cert.Low.T1004
public import KAM.LG00Cert.Low.T1005
public import KAM.LG00Cert.Low.T1006
public import KAM.LG00Cert.Low.T1007
public import KAM.LG00Cert.Low.T1008
public import KAM.LG00Cert.Low.T1009
public import KAM.LG00Cert.Low.T101
public import KAM.LG00Cert.Low.T1010
public import KAM.LG00Cert.Low.T1011
public import KAM.LG00Cert.Low.T1015
public import KAM.LG00Cert.Low.T1019
public import KAM.LG00Cert.Low.T102
public import KAM.LG00Cert.Low.T1023
public import KAM.LG00Cert.Low.T1024
public import KAM.LG00Cert.Low.T1028
public import KAM.LG00Cert.Low.T1033
public import KAM.LG00Cert.Low.T1034
public import KAM.LG00Cert.Low.T1038
public import KAM.LG00Cert.Low.T1043
public import KAM.LG00Cert.Low.T1044
public import KAM.LG00Cert.Low.T1045
public import KAM.LG00Cert.Low.T1046
public import KAM.LG00Cert.Low.T1050
public import KAM.LG00Cert.Low.T1051
public import KAM.LG00Cert.Low.T1062
public import KAM.LG00Cert.Low.T1063
public import KAM.LG00Cert.Low.T1064
public import KAM.LG00Cert.Low.T1065
public import KAM.LG00Cert.Low.T1066
public import KAM.LG00Cert.Low.T1067
public import KAM.LG00Cert.Low.T1068
public import KAM.LG00Cert.Low.T1069
public import KAM.LG00Cert.Low.T1070
public import KAM.LG00Cert.Low.T1071
public import KAM.LG00Cert.Low.T1072
public import KAM.LG00Cert.Low.T1073
public import KAM.LG00Cert.Low.T1074
public import KAM.LG00Cert.Low.T1075
public import KAM.LG00Cert.Low.T1076
public import KAM.LG00Cert.Low.T1077
public import KAM.LG00Cert.Low.T1078
public import KAM.LG00Cert.Low.T1079
public import KAM.LG00Cert.Low.T1080
public import KAM.LG00Cert.Low.T1081
public import KAM.LG00Cert.Low.T1082
public import KAM.LG00Cert.Low.T1083
public import KAM.LG00Cert.Low.T1084
public import KAM.LG00Cert.Low.T1085
public import KAM.LG00Cert.Low.T1086
public import KAM.LG00Cert.Low.T1087
public import KAM.LG00Cert.Low.T1088
public import KAM.LG00Cert.Low.T1089
public import KAM.LG00Cert.Low.T1090
public import KAM.LG00Cert.Low.T1091
public import KAM.LG00Cert.Low.T1092
public import KAM.LG00Cert.Low.T1093
public import KAM.LG00Cert.Low.T1094
public import KAM.LG00Cert.Low.T1095
public import KAM.LG00Cert.Low.T1096
public import KAM.LG00Cert.Low.T1097
public import KAM.LG00Cert.Low.T1098
public import KAM.LG00Cert.Low.T1099
public import KAM.LG00Cert.Low.T11
public import KAM.LG00Cert.Low.T1100
public import KAM.LG00Cert.Low.T1101
public import KAM.LG00Cert.Low.T1102
public import KAM.LG00Cert.Low.T1103
public import KAM.LG00Cert.Low.T1104
public import KAM.LG00Cert.Low.T1105
public import KAM.LG00Cert.Low.T1106
public import KAM.LG00Cert.Low.T1107
public import KAM.LG00Cert.Low.T1108
public import KAM.LG00Cert.Low.T1109
public import KAM.LG00Cert.Low.T1110
public import KAM.LG00Cert.Low.T1111
public import KAM.LG00Cert.Low.T1112
public import KAM.LG00Cert.Low.T1113
public import KAM.LG00Cert.Low.T1114
public import KAM.LG00Cert.Low.T1115
public import KAM.LG00Cert.Low.T1116
public import KAM.LG00Cert.Low.T1117
public import KAM.LG00Cert.Low.T1118
public import KAM.LG00Cert.Low.T1119
public import KAM.LG00Cert.Low.T1120
public import KAM.LG00Cert.Low.T1121
public import KAM.LG00Cert.Low.T1122
public import KAM.LG00Cert.Low.T1123
public import KAM.LG00Cert.Low.T1124
public import KAM.LG00Cert.Low.T1125
public import KAM.LG00Cert.Low.T1126
public import KAM.LG00Cert.Low.T1127
public import KAM.LG00Cert.Low.T1128
public import KAM.LG00Cert.Low.T1129
public import KAM.LG00Cert.Low.T113
public import KAM.LG00Cert.Low.T1130
public import KAM.LG00Cert.Low.T1131
public import KAM.LG00Cert.Low.T1132
public import KAM.LG00Cert.Low.T1133
public import KAM.LG00Cert.Low.T1134
public import KAM.LG00Cert.Low.T1135
public import KAM.LG00Cert.Low.T1136
public import KAM.LG00Cert.Low.T1137
public import KAM.LG00Cert.Low.T1138
public import KAM.LG00Cert.Low.T1139
public import KAM.LG00Cert.Low.T114
public import KAM.LG00Cert.Low.T1149
public import KAM.LG00Cert.Low.T115
public import KAM.LG00Cert.Low.T1150
public import KAM.LG00Cert.Low.T1151
public import KAM.LG00Cert.Low.T1152
public import KAM.LG00Cert.Low.T1153
public import KAM.LG00Cert.Low.T1154
public import KAM.LG00Cert.Low.T1155
public import KAM.LG00Cert.Low.T1156
public import KAM.LG00Cert.Low.T1157
public import KAM.LG00Cert.Low.T1158
public import KAM.LG00Cert.Low.T1159
public import KAM.LG00Cert.Low.T116
public import KAM.LG00Cert.Low.T1160
public import KAM.LG00Cert.Low.T1161
public import KAM.LG00Cert.Low.T1162
public import KAM.LG00Cert.Low.T1163
public import KAM.LG00Cert.Low.T1164
public import KAM.LG00Cert.Low.T1167
public import KAM.LG00Cert.Low.T117
public import KAM.LG00Cert.Low.T1171
public import KAM.LG00Cert.Low.T1175
public import KAM.LG00Cert.Low.T118
public import KAM.LG00Cert.Low.T1180
public import KAM.LG00Cert.Low.T1184
public import KAM.LG00Cert.Low.T1188
public import KAM.LG00Cert.Low.T119
public import KAM.LG00Cert.Low.T1192
public import KAM.LG00Cert.Low.T1196
public import KAM.LG00Cert.Low.T12
public import KAM.LG00Cert.Low.T120
public import KAM.LG00Cert.Low.T1200
public import KAM.LG00Cert.Low.T1204
public import KAM.LG00Cert.Low.T1208
public import KAM.LG00Cert.Low.T1212
public import KAM.LG00Cert.Low.T1213
public import KAM.LG00Cert.Low.T1214
public import KAM.LG00Cert.Low.T1215
public import KAM.LG00Cert.Low.T1216
public import KAM.LG00Cert.Low.T1217
public import KAM.LG00Cert.Low.T1218
public import KAM.LG00Cert.Low.T1219
public import KAM.LG00Cert.Low.T1220
public import KAM.LG00Cert.Low.T1221
public import KAM.LG00Cert.Low.T1222
public import KAM.LG00Cert.Low.T1223
public import KAM.LG00Cert.Low.T1224
public import KAM.LG00Cert.Low.T1225
public import KAM.LG00Cert.Low.T1226
public import KAM.LG00Cert.Low.T1227
public import KAM.LG00Cert.Low.T1228
public import KAM.LG00Cert.Low.T1229
public import KAM.LG00Cert.Low.T123
public import KAM.LG00Cert.Low.T1230
public import KAM.LG00Cert.Low.T1231
public import KAM.LG00Cert.Low.T1232
public import KAM.LG00Cert.Low.T1233
public import KAM.LG00Cert.Low.T1234
public import KAM.LG00Cert.Low.T1235
public import KAM.LG00Cert.Low.T1236
public import KAM.LG00Cert.Low.T1237
public import KAM.LG00Cert.Low.T1238
public import KAM.LG00Cert.Low.T1239
public import KAM.LG00Cert.Low.T1240
public import KAM.LG00Cert.Low.T1241
public import KAM.LG00Cert.Low.T1242
public import KAM.LG00Cert.Low.T1243
public import KAM.LG00Cert.Low.T1244
public import KAM.LG00Cert.Low.T1245
public import KAM.LG00Cert.Low.T1255
public import KAM.LG00Cert.Low.T1256
public import KAM.LG00Cert.Low.T1257
public import KAM.LG00Cert.Low.T1258
public import KAM.LG00Cert.Low.T1259
public import KAM.LG00Cert.Low.T1260
public import KAM.LG00Cert.Low.T1261
public import KAM.LG00Cert.Low.T1262
public import KAM.LG00Cert.Low.T1263
public import KAM.LG00Cert.Low.T1264
public import KAM.LG00Cert.Low.T1265
public import KAM.LG00Cert.Low.T1266
public import KAM.LG00Cert.Low.T1267
public import KAM.LG00Cert.Low.T1268
public import KAM.LG00Cert.Low.T1269
public import KAM.LG00Cert.Low.T127
public import KAM.LG00Cert.Low.T1270
public import KAM.LG00Cert.Low.T1281
public import KAM.LG00Cert.Low.T1282
public import KAM.LG00Cert.Low.T1283
public import KAM.LG00Cert.Low.T1284
public import KAM.LG00Cert.Low.T1285
public import KAM.LG00Cert.Low.T1286
public import KAM.LG00Cert.Low.T1287
public import KAM.LG00Cert.Low.T1288
public import KAM.LG00Cert.Low.T1289
public import KAM.LG00Cert.Low.T1290
public import KAM.LG00Cert.Low.T1291
public import KAM.LG00Cert.Low.T1292
public import KAM.LG00Cert.Low.T1293
public import KAM.LG00Cert.Low.T1294
public import KAM.LG00Cert.Low.T1295
public import KAM.LG00Cert.Low.T1296
public import KAM.LG00Cert.Low.T13
public import KAM.LG00Cert.Low.T130
public import KAM.LG00Cert.Low.T1301
public import KAM.LG00Cert.Low.T1306
public import KAM.LG00Cert.Low.T1311
public import KAM.LG00Cert.Low.T1312
public import KAM.LG00Cert.Low.T1316
public import KAM.LG00Cert.Low.T1321
public import KAM.LG00Cert.Low.T1322
public import KAM.LG00Cert.Low.T1326
public import KAM.LG00Cert.Low.T1331
public import KAM.LG00Cert.Low.T1332
public import KAM.LG00Cert.Low.T1333
public import KAM.LG00Cert.Low.T1338
public import KAM.LG00Cert.Low.T1339
public import KAM.LG00Cert.Low.T134
public import KAM.LG00Cert.Low.T1340
public import KAM.LG00Cert.Low.T1341
public import KAM.LG00Cert.Low.T1342
public import KAM.LG00Cert.Low.T1343
public import KAM.LG00Cert.Low.T1344
public import KAM.LG00Cert.Low.T1345
public import KAM.LG00Cert.Low.T1346
public import KAM.LG00Cert.Low.T1347
public import KAM.LG00Cert.Low.T1348
public import KAM.LG00Cert.Low.T1349
public import KAM.LG00Cert.Low.T1350
public import KAM.LG00Cert.Low.T1351
public import KAM.LG00Cert.Low.T1352
public import KAM.LG00Cert.Low.T1353
public import KAM.LG00Cert.Low.T1354
public import KAM.LG00Cert.Low.T1355
public import KAM.LG00Cert.Low.T1356
public import KAM.LG00Cert.Low.T1357
public import KAM.LG00Cert.Low.T1358
public import KAM.LG00Cert.Low.T1359
public import KAM.LG00Cert.Low.T1360
public import KAM.LG00Cert.Low.T1361
public import KAM.LG00Cert.Low.T1362
public import KAM.LG00Cert.Low.T1363
public import KAM.LG00Cert.Low.T1364
public import KAM.LG00Cert.Low.T1365
public import KAM.LG00Cert.Low.T1366
public import KAM.LG00Cert.Low.T1367
public import KAM.LG00Cert.Low.T1368
public import KAM.LG00Cert.Low.T1369
public import KAM.LG00Cert.Low.T1370
public import KAM.LG00Cert.Low.T1371
public import KAM.LG00Cert.Low.T1372
public import KAM.LG00Cert.Low.T1373
public import KAM.LG00Cert.Low.T1374
public import KAM.LG00Cert.Low.T1375
public import KAM.LG00Cert.Low.T1376
public import KAM.LG00Cert.Low.T1377
public import KAM.LG00Cert.Low.T1378
public import KAM.LG00Cert.Low.T1379
public import KAM.LG00Cert.Low.T138
public import KAM.LG00Cert.Low.T1380
public import KAM.LG00Cert.Low.T1381
public import KAM.LG00Cert.Low.T1382
public import KAM.LG00Cert.Low.T1383
public import KAM.LG00Cert.Low.T1384
public import KAM.LG00Cert.Low.T1385
public import KAM.LG00Cert.Low.T1386
public import KAM.LG00Cert.Low.T1387
public import KAM.LG00Cert.Low.T1388
public import KAM.LG00Cert.Low.T1389
public import KAM.LG00Cert.Low.T1390
public import KAM.LG00Cert.Low.T1391
public import KAM.LG00Cert.Low.T1392
public import KAM.LG00Cert.Low.T1393
public import KAM.LG00Cert.Low.T1394
public import KAM.LG00Cert.Low.T1395
public import KAM.LG00Cert.Low.T1396
public import KAM.LG00Cert.Low.T1397
public import KAM.LG00Cert.Low.T1398
public import KAM.LG00Cert.Low.T1399
public import KAM.LG00Cert.Low.T14
public import KAM.LG00Cert.Low.T1409
public import KAM.LG00Cert.Low.T1410
public import KAM.LG00Cert.Low.T1411
public import KAM.LG00Cert.Low.T1412
public import KAM.LG00Cert.Low.T1413
public import KAM.LG00Cert.Low.T1414
public import KAM.LG00Cert.Low.T1415
public import KAM.LG00Cert.Low.T1416
public import KAM.LG00Cert.Low.T1417
public import KAM.LG00Cert.Low.T1418
public import KAM.LG00Cert.Low.T1419
public import KAM.LG00Cert.Low.T1420
public import KAM.LG00Cert.Low.T1421
public import KAM.LG00Cert.Low.T1422
public import KAM.LG00Cert.Low.T1423
public import KAM.LG00Cert.Low.T1424
public import KAM.LG00Cert.Low.T1425
public import KAM.LG00Cert.Low.T1426
public import KAM.LG00Cert.Low.T1427
public import KAM.LG00Cert.Low.T143
public import KAM.LG00Cert.Low.T144
public import KAM.LG00Cert.Low.T15
public import KAM.LG00Cert.Low.T154
public import KAM.LG00Cert.Low.T155
public import KAM.LG00Cert.Low.T156
public import KAM.LG00Cert.Low.T157
public import KAM.LG00Cert.Low.T158
public import KAM.LG00Cert.Low.T162
public import KAM.LG00Cert.Low.T163
public import KAM.LG00Cert.Low.T167
public import KAM.LG00Cert.Low.T168
public import KAM.LG00Cert.Low.T169
public import KAM.LG00Cert.Low.T173
public import KAM.LG00Cert.Low.T174
public import KAM.LG00Cert.Low.T175
public import KAM.LG00Cert.Low.T176
public import KAM.LG00Cert.Low.T177
public import KAM.LG00Cert.Low.T178
public import KAM.LG00Cert.Low.T179
public import KAM.LG00Cert.Low.T19
public import KAM.LG00Cert.Low.T190
public import KAM.LG00Cert.Low.T1904
public import KAM.LG00Cert.Low.T1905
public import KAM.LG00Cert.Low.T1906
public import KAM.LG00Cert.Low.T191
public import KAM.LG00Cert.Low.T192
public import KAM.LG00Cert.Low.T193
public import KAM.LG00Cert.Low.T194
public import KAM.LG00Cert.Low.T195
public import KAM.LG00Cert.Low.T196
public import KAM.LG00Cert.Low.T197
public import KAM.LG00Cert.Low.T198
public import KAM.LG00Cert.Low.T199
public import KAM.LG00Cert.Low.T20
public import KAM.LG00Cert.Low.T200
public import KAM.LG00Cert.Low.T201
public import KAM.LG00Cert.Low.T202
public import KAM.LG00Cert.Low.T203
public import KAM.LG00Cert.Low.T204
public import KAM.LG00Cert.Low.T205
public import KAM.LG00Cert.Low.T206
public import KAM.LG00Cert.Low.T207
public import KAM.LG00Cert.Low.T208
public import KAM.LG00Cert.Low.T209
public import KAM.LG00Cert.Low.T210
public import KAM.LG00Cert.Low.T221
public import KAM.LG00Cert.Low.T222
public import KAM.LG00Cert.Low.T223
public import KAM.LG00Cert.Low.T224
public import KAM.LG00Cert.Low.T225
public import KAM.LG00Cert.Low.T226
public import KAM.LG00Cert.Low.T227
public import KAM.LG00Cert.Low.T228
public import KAM.LG00Cert.Low.T229
public import KAM.LG00Cert.Low.T230
public import KAM.LG00Cert.Low.T231
public import KAM.LG00Cert.Low.T232
public import KAM.LG00Cert.Low.T233
public import KAM.LG00Cert.Low.T234
public import KAM.LG00Cert.Low.T235
public import KAM.LG00Cert.Low.T236
public import KAM.LG00Cert.Low.T24
public import KAM.LG00Cert.Low.T240
public import KAM.LG00Cert.Low.T244
public import KAM.LG00Cert.Low.T249
public import KAM.LG00Cert.Low.T25
public import KAM.LG00Cert.Low.T254
public import KAM.LG00Cert.Low.T258
public import KAM.LG00Cert.Low.T262
public import KAM.LG00Cert.Low.T266
public import KAM.LG00Cert.Low.T270
public import KAM.LG00Cert.Low.T274
public import KAM.LG00Cert.Low.T278
public import KAM.LG00Cert.Low.T282
public import KAM.LG00Cert.Low.T286
public import KAM.LG00Cert.Low.T290
public import KAM.LG00Cert.Low.T294
public import KAM.LG00Cert.Low.T295
public import KAM.LG00Cert.Low.T299
public import KAM.LG00Cert.Low.T30
public import KAM.LG00Cert.Low.T303
public import KAM.LG00Cert.Low.T304
public import KAM.LG00Cert.Low.T305
public import KAM.LG00Cert.Low.T309
public import KAM.LG00Cert.Low.T31
public import KAM.LG00Cert.Low.T310
public import KAM.LG00Cert.Low.T313
public import KAM.LG00Cert.Low.T318
public import KAM.LG00Cert.Low.T319
public import KAM.LG00Cert.Low.T32
public import KAM.LG00Cert.Low.T320
public import KAM.LG00Cert.Low.T321
public import KAM.LG00Cert.Low.T322
public import KAM.LG00Cert.Low.T323
public import KAM.LG00Cert.Low.T324
public import KAM.LG00Cert.Low.T325
public import KAM.LG00Cert.Low.T326
public import KAM.LG00Cert.Low.T327
public import KAM.LG00Cert.Low.T328
public import KAM.LG00Cert.Low.T329
public import KAM.LG00Cert.Low.T33
public import KAM.LG00Cert.Low.T330
public import KAM.LG00Cert.Low.T331
public import KAM.LG00Cert.Low.T34
public import KAM.LG00Cert.Low.T342
public import KAM.LG00Cert.Low.T343
public import KAM.LG00Cert.Low.T344
public import KAM.LG00Cert.Low.T345
public import KAM.LG00Cert.Low.T346
public import KAM.LG00Cert.Low.T347
public import KAM.LG00Cert.Low.T348
public import KAM.LG00Cert.Low.T349
public import KAM.LG00Cert.Low.T35
public import KAM.LG00Cert.Low.T350
public import KAM.LG00Cert.Low.T351
public import KAM.LG00Cert.Low.T352
public import KAM.LG00Cert.Low.T353
public import KAM.LG00Cert.Low.T354
public import KAM.LG00Cert.Low.T355
public import KAM.LG00Cert.Low.T356
public import KAM.LG00Cert.Low.T357
public import KAM.LG00Cert.Low.T358
public import KAM.LG00Cert.Low.T359
public import KAM.LG00Cert.Low.T36
public import KAM.LG00Cert.Low.T360
public import KAM.LG00Cert.Low.T361
public import KAM.LG00Cert.Low.T362
public import KAM.LG00Cert.Low.T363
public import KAM.LG00Cert.Low.T364
public import KAM.LG00Cert.Low.T365
public import KAM.LG00Cert.Low.T366
public import KAM.LG00Cert.Low.T367
public import KAM.LG00Cert.Low.T368
public import KAM.LG00Cert.Low.T369
public import KAM.LG00Cert.Low.T370
public import KAM.LG00Cert.Low.T371
public import KAM.LG00Cert.Low.T372
public import KAM.LG00Cert.Low.T373
public import KAM.LG00Cert.Low.T374
public import KAM.LG00Cert.Low.T375
public import KAM.LG00Cert.Low.T376
public import KAM.LG00Cert.Low.T377
public import KAM.LG00Cert.Low.T378
public import KAM.LG00Cert.Low.T379
public import KAM.LG00Cert.Low.T380
public import KAM.LG00Cert.Low.T381
public import KAM.LG00Cert.Low.T382
public import KAM.LG00Cert.Low.T383
public import KAM.LG00Cert.Low.T384
public import KAM.LG00Cert.Low.T385
public import KAM.LG00Cert.Low.T386
public import KAM.LG00Cert.Low.T387
public import KAM.LG00Cert.Low.T388
public import KAM.LG00Cert.Low.T389
public import KAM.LG00Cert.Low.T390
public import KAM.LG00Cert.Low.T391
public import KAM.LG00Cert.Low.T392
public import KAM.LG00Cert.Low.T393
public import KAM.LG00Cert.Low.T404
public import KAM.LG00Cert.Low.T405
public import KAM.LG00Cert.Low.T406
public import KAM.LG00Cert.Low.T407
public import KAM.LG00Cert.Low.T408
public import KAM.LG00Cert.Low.T409
public import KAM.LG00Cert.Low.T410
public import KAM.LG00Cert.Low.T411
public import KAM.LG00Cert.Low.T412
public import KAM.LG00Cert.Low.T413
public import KAM.LG00Cert.Low.T414
public import KAM.LG00Cert.Low.T415
public import KAM.LG00Cert.Low.T416
public import KAM.LG00Cert.Low.T417
public import KAM.LG00Cert.Low.T418
public import KAM.LG00Cert.Low.T419
public import KAM.LG00Cert.Low.T422
public import KAM.LG00Cert.Low.T426
public import KAM.LG00Cert.Low.T430
public import KAM.LG00Cert.Low.T434
public import KAM.LG00Cert.Low.T437
public import KAM.LG00Cert.Low.T440
public import KAM.LG00Cert.Low.T444
public import KAM.LG00Cert.Low.T448
public import KAM.LG00Cert.Low.T451
public import KAM.LG00Cert.Low.T454
public import KAM.LG00Cert.Low.T458
public import KAM.LG00Cert.Low.T462
public import KAM.LG00Cert.Low.T466
public import KAM.LG00Cert.Low.T47
public import KAM.LG00Cert.Low.T470
public import KAM.LG00Cert.Low.T475
public import KAM.LG00Cert.Low.T479
public import KAM.LG00Cert.Low.T48
public import KAM.LG00Cert.Low.T483
public import KAM.LG00Cert.Low.T488
public import KAM.LG00Cert.Low.T49
public import KAM.LG00Cert.Low.T493
public import KAM.LG00Cert.Low.T494
public import KAM.LG00Cert.Low.T495
public import KAM.LG00Cert.Low.T50
public import KAM.LG00Cert.Low.T500
public import KAM.LG00Cert.Low.T501
public import KAM.LG00Cert.Low.T502
public import KAM.LG00Cert.Low.T503
public import KAM.LG00Cert.Low.T504
public import KAM.LG00Cert.Low.T505
public import KAM.LG00Cert.Low.T51
public import KAM.LG00Cert.Low.T516
public import KAM.LG00Cert.Low.T517
public import KAM.LG00Cert.Low.T518
public import KAM.LG00Cert.Low.T519
public import KAM.LG00Cert.Low.T52
public import KAM.LG00Cert.Low.T520
public import KAM.LG00Cert.Low.T521
public import KAM.LG00Cert.Low.T524
public import KAM.LG00Cert.Low.T529
public import KAM.LG00Cert.Low.T53
public import KAM.LG00Cert.Low.T533
public import KAM.LG00Cert.Low.T538
public import KAM.LG00Cert.Low.T543
public import KAM.LG00Cert.Low.T544
public import KAM.LG00Cert.Low.T549
public import KAM.LG00Cert.Low.T550
public import KAM.LG00Cert.Low.T553
public import KAM.LG00Cert.Low.T558
public import KAM.LG00Cert.Low.T559
public import KAM.LG00Cert.Low.T56
public import KAM.LG00Cert.Low.T560
public import KAM.LG00Cert.Low.T561
public import KAM.LG00Cert.Low.T562
public import KAM.LG00Cert.Low.T563
public import KAM.LG00Cert.Low.T564
public import KAM.LG00Cert.Low.T565
public import KAM.LG00Cert.Low.T566
public import KAM.LG00Cert.Low.T567
public import KAM.LG00Cert.Low.T568
public import KAM.LG00Cert.Low.T569
public import KAM.LG00Cert.Low.T570
public import KAM.LG00Cert.Low.T571
public import KAM.LG00Cert.Low.T572
public import KAM.LG00Cert.Low.T573
public import KAM.LG00Cert.Low.T574
public import KAM.LG00Cert.Low.T575
public import KAM.LG00Cert.Low.T576
public import KAM.LG00Cert.Low.T577
public import KAM.LG00Cert.Low.T578
public import KAM.LG00Cert.Low.T579
public import KAM.LG00Cert.Low.T580
public import KAM.LG00Cert.Low.T581
public import KAM.LG00Cert.Low.T582
public import KAM.LG00Cert.Low.T583
public import KAM.LG00Cert.Low.T584
public import KAM.LG00Cert.Low.T585
public import KAM.LG00Cert.Low.T586
public import KAM.LG00Cert.Low.T587
public import KAM.LG00Cert.Low.T588
public import KAM.LG00Cert.Low.T589
public import KAM.LG00Cert.Low.T590
public import KAM.LG00Cert.Low.T591
public import KAM.LG00Cert.Low.T592
public import KAM.LG00Cert.Low.T593
public import KAM.LG00Cert.Low.T594
public import KAM.LG00Cert.Low.T595
public import KAM.LG00Cert.Low.T596
public import KAM.LG00Cert.Low.T597
public import KAM.LG00Cert.Low.T598
public import KAM.LG00Cert.Low.T599
public import KAM.LG00Cert.Low.T61
public import KAM.LG00Cert.Low.T610
public import KAM.LG00Cert.Low.T611
public import KAM.LG00Cert.Low.T612
public import KAM.LG00Cert.Low.T613
public import KAM.LG00Cert.Low.T614
public import KAM.LG00Cert.Low.T615
public import KAM.LG00Cert.Low.T616
public import KAM.LG00Cert.Low.T617
public import KAM.LG00Cert.Low.T618
public import KAM.LG00Cert.Low.T619
public import KAM.LG00Cert.Low.T620
public import KAM.LG00Cert.Low.T621
public import KAM.LG00Cert.Low.T622
public import KAM.LG00Cert.Low.T623
public import KAM.LG00Cert.Low.T624
public import KAM.LG00Cert.Low.T625
public import KAM.LG00Cert.Low.T626
public import KAM.LG00Cert.Low.T627
public import KAM.LG00Cert.Low.T628
public import KAM.LG00Cert.Low.T629
public import KAM.LG00Cert.Low.T630
public import KAM.LG00Cert.Low.T631
public import KAM.LG00Cert.Low.T641
public import KAM.LG00Cert.Low.T642
public import KAM.LG00Cert.Low.T643
public import KAM.LG00Cert.Low.T644
public import KAM.LG00Cert.Low.T645
public import KAM.LG00Cert.Low.T646
public import KAM.LG00Cert.Low.T647
public import KAM.LG00Cert.Low.T648
public import KAM.LG00Cert.Low.T649
public import KAM.LG00Cert.Low.T65
public import KAM.LG00Cert.Low.T650
public import KAM.LG00Cert.Low.T651
public import KAM.LG00Cert.Low.T652
public import KAM.LG00Cert.Low.T653
public import KAM.LG00Cert.Low.T654
public import KAM.LG00Cert.Low.T655
public import KAM.LG00Cert.Low.T656
public import KAM.LG00Cert.Low.T660
public import KAM.LG00Cert.Low.T664
public import KAM.LG00Cert.Low.T668
public import KAM.LG00Cert.Low.T672
public import KAM.LG00Cert.Low.T676
public import KAM.LG00Cert.Low.T680
public import KAM.LG00Cert.Low.T684
public import KAM.LG00Cert.Low.T688
public import KAM.LG00Cert.Low.T69
public import KAM.LG00Cert.Low.T692
public import KAM.LG00Cert.Low.T696
public import KAM.LG00Cert.Low.T700
public import KAM.LG00Cert.Low.T704
public import KAM.LG00Cert.Low.T708
public import KAM.LG00Cert.Low.T712
public import KAM.LG00Cert.Low.T717
public import KAM.LG00Cert.Low.T722
public import KAM.LG00Cert.Low.T726
public import KAM.LG00Cert.Low.T73
public import KAM.LG00Cert.Low.T730
public import KAM.LG00Cert.Low.T735
public import KAM.LG00Cert.Low.T736
public import KAM.LG00Cert.Low.T737
public import KAM.LG00Cert.Low.T74
public import KAM.LG00Cert.Low.T742
public import KAM.LG00Cert.Low.T743
public import KAM.LG00Cert.Low.T746
public import KAM.LG00Cert.Low.T751
public import KAM.LG00Cert.Low.T752
public import KAM.LG00Cert.Low.T753
public import KAM.LG00Cert.Low.T754
public import KAM.LG00Cert.Low.T755
public import KAM.LG00Cert.Low.T756
public import KAM.LG00Cert.Low.T757
public import KAM.LG00Cert.Low.T758
public import KAM.LG00Cert.Low.T759
public import KAM.LG00Cert.Low.T760
public import KAM.LG00Cert.Low.T761
public import KAM.LG00Cert.Low.T762
public import KAM.LG00Cert.Low.T763
public import KAM.LG00Cert.Low.T773
public import KAM.LG00Cert.Low.T774
public import KAM.LG00Cert.Low.T775
public import KAM.LG00Cert.Low.T776
public import KAM.LG00Cert.Low.T777
public import KAM.LG00Cert.Low.T780
public import KAM.LG00Cert.Low.T784
public import KAM.LG00Cert.Low.T788
public import KAM.LG00Cert.Low.T79
public import KAM.LG00Cert.Low.T792
public import KAM.LG00Cert.Low.T796
public import KAM.LG00Cert.Low.T80
public import KAM.LG00Cert.Low.T801
public import KAM.LG00Cert.Low.T802
public import KAM.LG00Cert.Low.T806
public import KAM.LG00Cert.Low.T811
public import KAM.LG00Cert.Low.T816
public import KAM.LG00Cert.Low.T820
public import KAM.LG00Cert.Low.T821
public import KAM.LG00Cert.Low.T826
public import KAM.LG00Cert.Low.T83
public import KAM.LG00Cert.Low.T831
public import KAM.LG00Cert.Low.T836
public import KAM.LG00Cert.Low.T840
public import KAM.LG00Cert.Low.T841
public import KAM.LG00Cert.Low.T846
public import KAM.LG00Cert.Low.T851
public import KAM.LG00Cert.Low.T856
public import KAM.LG00Cert.Low.T860
public import KAM.LG00Cert.Low.T865
public import KAM.LG00Cert.Low.T870
public import KAM.LG00Cert.Low.T874
public import KAM.LG00Cert.Low.T875
public import KAM.LG00Cert.Low.T88
public import KAM.LG00Cert.Low.T886
public import KAM.LG00Cert.Low.T887
public import KAM.LG00Cert.Low.T888
public import KAM.LG00Cert.Low.T889
public import KAM.LG00Cert.Low.T89
public import KAM.LG00Cert.Low.T890
public import KAM.LG00Cert.Low.T891
public import KAM.LG00Cert.Low.T892
public import KAM.LG00Cert.Low.T893
public import KAM.LG00Cert.Low.T894
public import KAM.LG00Cert.Low.T895
public import KAM.LG00Cert.Low.T896
public import KAM.LG00Cert.Low.T897
public import KAM.LG00Cert.Low.T898
public import KAM.LG00Cert.Low.T899
public import KAM.LG00Cert.Low.T90
public import KAM.LG00Cert.Low.T900
public import KAM.LG00Cert.Low.T91
public import KAM.LG00Cert.Low.T911
public import KAM.LG00Cert.Low.T912
public import KAM.LG00Cert.Low.T913
public import KAM.LG00Cert.Low.T914
public import KAM.LG00Cert.Low.T915
public import KAM.LG00Cert.Low.T916
public import KAM.LG00Cert.Low.T917
public import KAM.LG00Cert.Low.T918
public import KAM.LG00Cert.Low.T919
public import KAM.LG00Cert.Low.T92
public import KAM.LG00Cert.Low.T920
public import KAM.LG00Cert.Low.T921
public import KAM.LG00Cert.Low.T922
public import KAM.LG00Cert.Low.T923
public import KAM.LG00Cert.Low.T924
public import KAM.LG00Cert.Low.T925
public import KAM.LG00Cert.Low.T926
public import KAM.LG00Cert.Low.T927
public import KAM.LG00Cert.Low.T928
public import KAM.LG00Cert.Low.T93
public import KAM.LG00Cert.Low.T938
public import KAM.LG00Cert.Low.T939
public import KAM.LG00Cert.Low.T94
public import KAM.LG00Cert.Low.T940
public import KAM.LG00Cert.Low.T941
public import KAM.LG00Cert.Low.T942
public import KAM.LG00Cert.Low.T943
public import KAM.LG00Cert.Low.T944
public import KAM.LG00Cert.Low.T945
public import KAM.LG00Cert.Low.T946
public import KAM.LG00Cert.Low.T947
public import KAM.LG00Cert.Low.T948
public import KAM.LG00Cert.Low.T949
public import KAM.LG00Cert.Low.T95
public import KAM.LG00Cert.Low.T950
public import KAM.LG00Cert.Low.T951
public import KAM.LG00Cert.Low.T952
public import KAM.LG00Cert.Low.T953
public import KAM.LG00Cert.Low.T954
public import KAM.LG00Cert.Low.T955
public import KAM.LG00Cert.Low.T956
public import KAM.LG00Cert.Low.T957
public import KAM.LG00Cert.Low.T958
public import KAM.LG00Cert.Low.T959
public import KAM.LG00Cert.Low.T96
public import KAM.LG00Cert.Low.T960
public import KAM.LG00Cert.Low.T961
public import KAM.LG00Cert.Low.T962
public import KAM.LG00Cert.Low.T963
public import KAM.LG00Cert.Low.T964
public import KAM.LG00Cert.Low.T965
public import KAM.LG00Cert.Low.T966
public import KAM.LG00Cert.Low.T967
public import KAM.LG00Cert.Low.T968
public import KAM.LG00Cert.Low.T969
public import KAM.LG00Cert.Low.T97
public import KAM.LG00Cert.Low.T970
public import KAM.LG00Cert.Low.T971
public import KAM.LG00Cert.Low.T972
public import KAM.LG00Cert.Low.T973
public import KAM.LG00Cert.Low.T974
public import KAM.LG00Cert.Low.T975
public import KAM.LG00Cert.Low.T976
public import KAM.LG00Cert.Low.T977
public import KAM.LG00Cert.Low.T978
public import KAM.LG00Cert.Low.T979
public import KAM.LG00Cert.Low.T98
public import KAM.LG00Cert.Low.T980
public import KAM.LG00Cert.Low.T981
public import KAM.LG00Cert.Low.T982
public import KAM.LG00Cert.Low.T983
public import KAM.LG00Cert.Low.T984
public import KAM.LG00Cert.Low.T99
public import KAM.LG00Cert.Low.T995
public import KAM.LG00Cert.Low.T996
public import KAM.LG00Cert.Low.T997
public import KAM.LG00Cert.Low.T998
public import KAM.LG00Cert.Low.T999
public import Mathlib.Data.Fin.VecNotation

/-!
# LG00 Low stage, module 1907 (generated)

Pieces: PlanL13 (plan), PlanL14 (plan), Plan (plan), Want (plan), Segs0 (assembly), Segs1
  (assembly), Segs2 (assembly), Segs3 (assembly), Segs4 (assembly), Segs5 (assembly), Segs6
  (assembly).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

theorem lg00PlanLowL_13 :
    ((lg00CkptLow.ledger.drop 2782).take 214).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLowL_14 :
    ((lg00CkptLow.ledger.drop 2996).take 47).all (ledExpOk lg00CkptLow) = true := by
  decide +kernel

theorem lg00PlanLow : lg00CkptLow.planOk lg00Jet.prog.ops.length = true :=
  planOk_of_parts (ss := [68, 68, 64, 61, 68, 57, 61, 73, 64, 64, 57, 64, 65, 56, 60, 66, 60, 80,
    7]) (ls := [214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 214, 47])
    lg00PlanLowHd (ChunkAll.cons lg00PlanLowS_0 (ChunkAll.cons lg00PlanLowS_1 (ChunkAll.cons
    lg00PlanLowS_2 (ChunkAll.cons lg00PlanLowS_3 (ChunkAll.cons lg00PlanLowS_4 (ChunkAll.cons
    lg00PlanLowS_5 (ChunkAll.cons lg00PlanLowS_6 (ChunkAll.cons lg00PlanLowS_7 (ChunkAll.cons
    lg00PlanLowS_8 (ChunkAll.cons lg00PlanLowS_9 (ChunkAll.cons lg00PlanLowS_10 (ChunkAll.cons
    lg00PlanLowS_11 (ChunkAll.cons lg00PlanLowS_12 (ChunkAll.cons lg00PlanLowS_13 (ChunkAll.cons
    lg00PlanLowS_14 (ChunkAll.cons lg00PlanLowS_15 (ChunkAll.cons lg00PlanLowS_16 (ChunkAll.cons
    lg00PlanLowS_17 (ChunkAll.cons lg00PlanLowS_18 ChunkAll.nil)))))))))))))))))))
    (by decide +kernel) (ChunkAll.cons lg00PlanLowL_0 (ChunkAll.cons lg00PlanLowL_1 (ChunkAll.cons
    lg00PlanLowL_2 (ChunkAll.cons lg00PlanLowL_3 (ChunkAll.cons lg00PlanLowL_4 (ChunkAll.cons
    lg00PlanLowL_5 (ChunkAll.cons lg00PlanLowL_6 (ChunkAll.cons lg00PlanLowL_7 (ChunkAll.cons
    lg00PlanLowL_8 (ChunkAll.cons lg00PlanLowL_9 (ChunkAll.cons lg00PlanLowL_10 (ChunkAll.cons
    lg00PlanLowL_11 (ChunkAll.cons lg00PlanLowL_12 (ChunkAll.cons lg00PlanLowL_13 (ChunkAll.cons
    lg00PlanLowL_14 ChunkAll.nil))))))))))))))) (by decide +kernel)

theorem lg00WantLow : lg00CkptLow.wantedOk (torsionSlots 2 lg00Jet) = true := by
  decide +kernel

theorem lg00SegsOkLow_0 :
    ∀ j, 0 ≤ j → j < 128 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 64 (range_join 32 (range_join 16 (range_join 8 (range_join 4 (range_join 2
    (range_join 1 (range_one 0 lg00SegLow_0) (range_one 1 lg00SegLow_1)) (range_join 3 (range_one 2
    lg00SegLow_2) (range_one 3 lg00SegLow_3))) (range_join 6 (range_join 5 (range_one 4
    lg00SegLow_4) (range_one 5 lg00SegLow_5)) (range_join 7 (range_one 6 lg00SegLow_6) (range_one 7
    lg00SegLow_7)))) (range_join 12 (range_join 10 (range_join 9 (range_one 8 lg00SegLow_8)
    (range_one 9 lg00SegLow_9)) (range_join 11 (range_one 10 lg00SegLow_10) (range_one 11
    lg00SegLow_11))) (range_join 14 (range_join 13 (range_one 12 lg00SegLow_12) (range_one 13
    lg00SegLow_13)) (range_join 15 (range_one 14 lg00SegLow_14) (range_one 15 lg00SegLow_15)))))
    (range_join 24 (range_join 20 (range_join 18 (range_join 17 (range_one 16 lg00SegLow_16)
    (range_one 17 lg00SegLow_17)) (range_join 19 (range_one 18 lg00SegLow_18) (range_one 19
    lg00SegLow_19))) (range_join 22 (range_join 21 (range_one 20 lg00SegLow_20) (range_one 21
    lg00SegLow_21)) (range_join 23 (range_one 22 lg00SegLow_22) (range_one 23 lg00SegLow_23))))
    (range_join 28 (range_join 26 (range_join 25 (range_one 24 lg00SegLow_24) (range_one 25
    lg00SegLow_25)) (range_join 27 (range_one 26 lg00SegLow_26) (range_one 27 lg00SegLow_27)))
    (range_join 30 (range_join 29 (range_one 28 lg00SegLow_28) (range_one 29 lg00SegLow_29))
    (range_join 31 (range_one 30 lg00SegLow_30) (range_one 31 lg00SegLow_31)))))) (range_join 48
    (range_join 40 (range_join 36 (range_join 34 (range_join 33 (range_one 32 lg00SegLow_32)
    (range_one 33 lg00SegLow_33)) (range_join 35 (range_one 34 lg00SegLow_34) (range_one 35
    lg00SegLow_35))) (range_join 38 (range_join 37 (range_one 36 lg00SegLow_36) (range_one 37
    lg00SegLow_37)) (range_join 39 (range_one 38 lg00SegLow_38) (range_one 39 lg00SegLow_39))))
    (range_join 44 (range_join 42 (range_join 41 (range_one 40 lg00SegLow_40) (range_one 41
    lg00SegLow_41)) (range_join 43 (range_one 42 lg00SegLow_42) (range_one 43 lg00SegLow_43)))
    (range_join 46 (range_join 45 (range_one 44 lg00SegLow_44) (range_one 45 lg00SegLow_45))
    (range_join 47 (range_one 46 lg00SegLow_46) (range_one 47 lg00SegLow_47))))) (range_join 56
    (range_join 52 (range_join 50 (range_join 49 (range_one 48 lg00SegLow_48) (range_one 49
    lg00SegLow_49)) (range_join 51 (range_one 50 lg00SegLow_50) (range_one 51 lg00SegLow_51)))
    (range_join 54 (range_join 53 (range_one 52 lg00SegLow_52) (range_one 53 lg00SegLow_53))
    (range_join 55 (range_one 54 lg00SegLow_54) (range_one 55 lg00SegLow_55)))) (range_join 60
    (range_join 58 (range_join 57 (range_one 56 lg00SegLow_56) (range_one 57 lg00SegLow_57))
    (range_join 59 (range_one 58 lg00SegLow_58) (range_one 59 lg00SegLow_59))) (range_join 62
    (range_join 61 (range_one 60 lg00SegLow_60) (range_one 61 lg00SegLow_61)) (range_join 63
    (range_one 62 lg00SegLow_62) (range_one 63 lg00SegLow_63))))))) (range_join 96 (range_join 80
    (range_join 72 (range_join 68 (range_join 66 (range_join 65 (range_one 64 lg00SegLow_64)
    (range_one 65 lg00SegLow_65)) (range_join 67 (range_one 66 lg00SegLow_66) (range_one 67
    lg00SegLow_67))) (range_join 70 (range_join 69 (range_one 68 lg00SegLow_68) (range_one 69
    lg00SegLow_69)) (range_join 71 (range_one 70 lg00SegLow_70) (range_one 71 lg00SegLow_71))))
    (range_join 76 (range_join 74 (range_join 73 (range_one 72 lg00SegLow_72) (range_one 73
    lg00SegLow_73)) (range_join 75 (range_one 74 lg00SegLow_74) (range_one 75 lg00SegLow_75)))
    (range_join 78 (range_join 77 (range_one 76 lg00SegLow_76) (range_one 77 lg00SegLow_77))
    (range_join 79 (range_one 78 lg00SegLow_78) (range_one 79 lg00SegLow_79))))) (range_join 88
    (range_join 84 (range_join 82 (range_join 81 (range_one 80 lg00SegLow_80) (range_one 81
    lg00SegLow_81)) (range_join 83 (range_one 82 lg00SegLow_82) (range_one 83 lg00SegLow_83)))
    (range_join 86 (range_join 85 (range_one 84 lg00SegLow_84) (range_one 85 lg00SegLow_85))
    (range_join 87 (range_one 86 lg00SegLow_86) (range_one 87 lg00SegLow_87)))) (range_join 92
    (range_join 90 (range_join 89 (range_one 88 lg00SegLow_88) (range_one 89 lg00SegLow_89))
    (range_join 91 (range_one 90 lg00SegLow_90) (range_one 91 lg00SegLow_91))) (range_join 94
    (range_join 93 (range_one 92 lg00SegLow_92) (range_one 93 lg00SegLow_93)) (range_join 95
    (range_one 94 lg00SegLow_94) (range_one 95 lg00SegLow_95)))))) (range_join 112 (range_join 104
    (range_join 100 (range_join 98 (range_join 97 (range_one 96 lg00SegLow_96) (range_one 97
    lg00SegLow_97)) (range_join 99 (range_one 98 lg00SegLow_98) (range_one 99 lg00SegLow_99)))
    (range_join 102 (range_join 101 (range_one 100 lg00SegLow_100) (range_one 101 lg00SegLow_101))
    (range_join 103 (range_one 102 lg00SegLow_102) (range_one 103 lg00SegLow_103)))) (range_join
    108 (range_join 106 (range_join 105 (range_one 104 lg00SegLow_104) (range_one 105
    lg00SegLow_105)) (range_join 107 (range_one 106 lg00SegLow_106) (range_one 107
    lg00SegLow_107))) (range_join 110 (range_join 109 (range_one 108 lg00SegLow_108) (range_one 109
    lg00SegLow_109)) (range_join 111 (range_one 110 lg00SegLow_110) (range_one 111
    lg00SegLow_111))))) (range_join 120 (range_join 116 (range_join 114 (range_join 113 (range_one
    112 lg00SegLow_112) (range_one 113 lg00SegLow_113)) (range_join 115 (range_one 114
    lg00SegLow_114) (range_one 115 lg00SegLow_115))) (range_join 118 (range_join 117 (range_one 116
    lg00SegLow_116) (range_one 117 lg00SegLow_117)) (range_join 119 (range_one 118 lg00SegLow_118)
    (range_one 119 lg00SegLow_119)))) (range_join 124 (range_join 122 (range_join 121 (range_one
    120 lg00SegLow_120) (range_one 121 lg00SegLow_121)) (range_join 123 (range_one 122
    lg00SegLow_122) (range_one 123 lg00SegLow_123))) (range_join 126 (range_join 125 (range_one 124
    lg00SegLow_124) (range_one 125 lg00SegLow_125)) (range_join 127 (range_one 126 lg00SegLow_126)
    (range_one 127 lg00SegLow_127))))))))

theorem lg00SegsOkLow_1 :
    ∀ j, 128 ≤ j → j < 256 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 192 (range_join 160 (range_join 144 (range_join 136 (range_join 132 (range_join 130
    (range_join 129 (range_one 128 lg00SegLow_128) (range_one 129 lg00SegLow_129)) (range_join 131
    (range_one 130 lg00SegLow_130) (range_one 131 lg00SegLow_131))) (range_join 134 (range_join 133
    (range_one 132 lg00SegLow_132) (range_one 133 lg00SegLow_133)) (range_join 135 (range_one 134
    lg00SegLow_134) (range_one 135 lg00SegLow_135)))) (range_join 140 (range_join 138 (range_join
    137 (range_one 136 lg00SegLow_136) (range_one 137 lg00SegLow_137)) (range_join 139 (range_one
    138 lg00SegLow_138) (range_one 139 lg00SegLow_139))) (range_join 142 (range_join 141 (range_one
    140 lg00SegLow_140) (range_one 141 lg00SegLow_141)) (range_join 143 (range_one 142
    lg00SegLow_142) (range_one 143 lg00SegLow_143))))) (range_join 152 (range_join 148 (range_join
    146 (range_join 145 (range_one 144 lg00SegLow_144) (range_one 145 lg00SegLow_145)) (range_join
    147 (range_one 146 lg00SegLow_146) (range_one 147 lg00SegLow_147))) (range_join 150 (range_join
    149 (range_one 148 lg00SegLow_148) (range_one 149 lg00SegLow_149)) (range_join 151 (range_one
    150 lg00SegLow_150) (range_one 151 lg00SegLow_151)))) (range_join 156 (range_join 154
    (range_join 153 (range_one 152 lg00SegLow_152) (range_one 153 lg00SegLow_153)) (range_join 155
    (range_one 154 lg00SegLow_154) (range_one 155 lg00SegLow_155))) (range_join 158 (range_join 157
    (range_one 156 lg00SegLow_156) (range_one 157 lg00SegLow_157)) (range_join 159 (range_one 158
    lg00SegLow_158) (range_one 159 lg00SegLow_159)))))) (range_join 176 (range_join 168 (range_join
    164 (range_join 162 (range_join 161 (range_one 160 lg00SegLow_160) (range_one 161
    lg00SegLow_161)) (range_join 163 (range_one 162 lg00SegLow_162) (range_one 163
    lg00SegLow_163))) (range_join 166 (range_join 165 (range_one 164 lg00SegLow_164) (range_one 165
    lg00SegLow_165)) (range_join 167 (range_one 166 lg00SegLow_166) (range_one 167
    lg00SegLow_167)))) (range_join 172 (range_join 170 (range_join 169 (range_one 168
    lg00SegLow_168) (range_one 169 lg00SegLow_169)) (range_join 171 (range_one 170 lg00SegLow_170)
    (range_one 171 lg00SegLow_171))) (range_join 174 (range_join 173 (range_one 172 lg00SegLow_172)
    (range_one 173 lg00SegLow_173)) (range_join 175 (range_one 174 lg00SegLow_174) (range_one 175
    lg00SegLow_175))))) (range_join 184 (range_join 180 (range_join 178 (range_join 177 (range_one
    176 lg00SegLow_176) (range_one 177 lg00SegLow_177)) (range_join 179 (range_one 178
    lg00SegLow_178) (range_one 179 lg00SegLow_179))) (range_join 182 (range_join 181 (range_one 180
    lg00SegLow_180) (range_one 181 lg00SegLow_181)) (range_join 183 (range_one 182 lg00SegLow_182)
    (range_one 183 lg00SegLow_183)))) (range_join 188 (range_join 186 (range_join 185 (range_one
    184 lg00SegLow_184) (range_one 185 lg00SegLow_185)) (range_join 187 (range_one 186
    lg00SegLow_186) (range_one 187 lg00SegLow_187))) (range_join 190 (range_join 189 (range_one 188
    lg00SegLow_188) (range_one 189 lg00SegLow_189)) (range_join 191 (range_one 190 lg00SegLow_190)
    (range_one 191 lg00SegLow_191))))))) (range_join 224 (range_join 208 (range_join 200
    (range_join 196 (range_join 194 (range_join 193 (range_one 192 lg00SegLow_192) (range_one 193
    lg00SegLow_193)) (range_join 195 (range_one 194 lg00SegLow_194) (range_one 195
    lg00SegLow_195))) (range_join 198 (range_join 197 (range_one 196 lg00SegLow_196) (range_one 197
    lg00SegLow_197)) (range_join 199 (range_one 198 lg00SegLow_198) (range_one 199
    lg00SegLow_199)))) (range_join 204 (range_join 202 (range_join 201 (range_one 200
    lg00SegLow_200) (range_one 201 lg00SegLow_201)) (range_join 203 (range_one 202 lg00SegLow_202)
    (range_one 203 lg00SegLow_203))) (range_join 206 (range_join 205 (range_one 204 lg00SegLow_204)
    (range_one 205 lg00SegLow_205)) (range_join 207 (range_one 206 lg00SegLow_206) (range_one 207
    lg00SegLow_207))))) (range_join 216 (range_join 212 (range_join 210 (range_join 209 (range_one
    208 lg00SegLow_208) (range_one 209 lg00SegLow_209)) (range_join 211 (range_one 210
    lg00SegLow_210) (range_one 211 lg00SegLow_211))) (range_join 214 (range_join 213 (range_one 212
    lg00SegLow_212) (range_one 213 lg00SegLow_213)) (range_join 215 (range_one 214 lg00SegLow_214)
    (range_one 215 lg00SegLow_215)))) (range_join 220 (range_join 218 (range_join 217 (range_one
    216 lg00SegLow_216) (range_one 217 lg00SegLow_217)) (range_join 219 (range_one 218
    lg00SegLow_218) (range_one 219 lg00SegLow_219))) (range_join 222 (range_join 221 (range_one 220
    lg00SegLow_220) (range_one 221 lg00SegLow_221)) (range_join 223 (range_one 222 lg00SegLow_222)
    (range_one 223 lg00SegLow_223)))))) (range_join 240 (range_join 232 (range_join 228 (range_join
    226 (range_join 225 (range_one 224 lg00SegLow_224) (range_one 225 lg00SegLow_225)) (range_join
    227 (range_one 226 lg00SegLow_226) (range_one 227 lg00SegLow_227))) (range_join 230 (range_join
    229 (range_one 228 lg00SegLow_228) (range_one 229 lg00SegLow_229)) (range_join 231 (range_one
    230 lg00SegLow_230) (range_one 231 lg00SegLow_231)))) (range_join 236 (range_join 234
    (range_join 233 (range_one 232 lg00SegLow_232) (range_one 233 lg00SegLow_233)) (range_join 235
    (range_one 234 lg00SegLow_234) (range_one 235 lg00SegLow_235))) (range_join 238 (range_join 237
    (range_one 236 lg00SegLow_236) (range_one 237 lg00SegLow_237)) (range_join 239 (range_one 238
    lg00SegLow_238) (range_one 239 lg00SegLow_239))))) (range_join 248 (range_join 244 (range_join
    242 (range_join 241 (range_one 240 lg00SegLow_240) (range_one 241 lg00SegLow_241)) (range_join
    243 (range_one 242 lg00SegLow_242) (range_one 243 lg00SegLow_243))) (range_join 246 (range_join
    245 (range_one 244 lg00SegLow_244) (range_one 245 lg00SegLow_245)) (range_join 247 (range_one
    246 lg00SegLow_246) (range_one 247 lg00SegLow_247)))) (range_join 252 (range_join 250
    (range_join 249 (range_one 248 lg00SegLow_248) (range_one 249 lg00SegLow_249)) (range_join 251
    (range_one 250 lg00SegLow_250) (range_one 251 lg00SegLow_251))) (range_join 254 (range_join 253
    (range_one 252 lg00SegLow_252) (range_one 253 lg00SegLow_253)) (range_join 255 (range_one 254
    lg00SegLow_254) (range_one 255 lg00SegLow_255))))))))

theorem lg00SegsOkLow_2 :
    ∀ j, 256 ≤ j → j < 384 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 320 (range_join 288 (range_join 272 (range_join 264 (range_join 260 (range_join 258
    (range_join 257 (range_one 256 lg00SegLow_256) (range_one 257 lg00SegLow_257)) (range_join 259
    (range_one 258 lg00SegLow_258) (range_one 259 lg00SegLow_259))) (range_join 262 (range_join 261
    (range_one 260 lg00SegLow_260) (range_one 261 lg00SegLow_261)) (range_join 263 (range_one 262
    lg00SegLow_262) (range_one 263 lg00SegLow_263)))) (range_join 268 (range_join 266 (range_join
    265 (range_one 264 lg00SegLow_264) (range_one 265 lg00SegLow_265)) (range_join 267 (range_one
    266 lg00SegLow_266) (range_one 267 lg00SegLow_267))) (range_join 270 (range_join 269 (range_one
    268 lg00SegLow_268) (range_one 269 lg00SegLow_269)) (range_join 271 (range_one 270
    lg00SegLow_270) (range_one 271 lg00SegLow_271))))) (range_join 280 (range_join 276 (range_join
    274 (range_join 273 (range_one 272 lg00SegLow_272) (range_one 273 lg00SegLow_273)) (range_join
    275 (range_one 274 lg00SegLow_274) (range_one 275 lg00SegLow_275))) (range_join 278 (range_join
    277 (range_one 276 lg00SegLow_276) (range_one 277 lg00SegLow_277)) (range_join 279 (range_one
    278 lg00SegLow_278) (range_one 279 lg00SegLow_279)))) (range_join 284 (range_join 282
    (range_join 281 (range_one 280 lg00SegLow_280) (range_one 281 lg00SegLow_281)) (range_join 283
    (range_one 282 lg00SegLow_282) (range_one 283 lg00SegLow_283))) (range_join 286 (range_join 285
    (range_one 284 lg00SegLow_284) (range_one 285 lg00SegLow_285)) (range_join 287 (range_one 286
    lg00SegLow_286) (range_one 287 lg00SegLow_287)))))) (range_join 304 (range_join 296 (range_join
    292 (range_join 290 (range_join 289 (range_one 288 lg00SegLow_288) (range_one 289
    lg00SegLow_289)) (range_join 291 (range_one 290 lg00SegLow_290) (range_one 291
    lg00SegLow_291))) (range_join 294 (range_join 293 (range_one 292 lg00SegLow_292) (range_one 293
    lg00SegLow_293)) (range_join 295 (range_one 294 lg00SegLow_294) (range_one 295
    lg00SegLow_295)))) (range_join 300 (range_join 298 (range_join 297 (range_one 296
    lg00SegLow_296) (range_one 297 lg00SegLow_297)) (range_join 299 (range_one 298 lg00SegLow_298)
    (range_one 299 lg00SegLow_299))) (range_join 302 (range_join 301 (range_one 300 lg00SegLow_300)
    (range_one 301 lg00SegLow_301)) (range_join 303 (range_one 302 lg00SegLow_302) (range_one 303
    lg00SegLow_303))))) (range_join 312 (range_join 308 (range_join 306 (range_join 305 (range_one
    304 lg00SegLow_304) (range_one 305 lg00SegLow_305)) (range_join 307 (range_one 306
    lg00SegLow_306) (range_one 307 lg00SegLow_307))) (range_join 310 (range_join 309 (range_one 308
    lg00SegLow_308) (range_one 309 lg00SegLow_309)) (range_join 311 (range_one 310 lg00SegLow_310)
    (range_one 311 lg00SegLow_311)))) (range_join 316 (range_join 314 (range_join 313 (range_one
    312 lg00SegLow_312) (range_one 313 lg00SegLow_313)) (range_join 315 (range_one 314
    lg00SegLow_314) (range_one 315 lg00SegLow_315))) (range_join 318 (range_join 317 (range_one 316
    lg00SegLow_316) (range_one 317 lg00SegLow_317)) (range_join 319 (range_one 318 lg00SegLow_318)
    (range_one 319 lg00SegLow_319))))))) (range_join 352 (range_join 336 (range_join 328
    (range_join 324 (range_join 322 (range_join 321 (range_one 320 lg00SegLow_320) (range_one 321
    lg00SegLow_321)) (range_join 323 (range_one 322 lg00SegLow_322) (range_one 323
    lg00SegLow_323))) (range_join 326 (range_join 325 (range_one 324 lg00SegLow_324) (range_one 325
    lg00SegLow_325)) (range_join 327 (range_one 326 lg00SegLow_326) (range_one 327
    lg00SegLow_327)))) (range_join 332 (range_join 330 (range_join 329 (range_one 328
    lg00SegLow_328) (range_one 329 lg00SegLow_329)) (range_join 331 (range_one 330 lg00SegLow_330)
    (range_one 331 lg00SegLow_331))) (range_join 334 (range_join 333 (range_one 332 lg00SegLow_332)
    (range_one 333 lg00SegLow_333)) (range_join 335 (range_one 334 lg00SegLow_334) (range_one 335
    lg00SegLow_335))))) (range_join 344 (range_join 340 (range_join 338 (range_join 337 (range_one
    336 lg00SegLow_336) (range_one 337 lg00SegLow_337)) (range_join 339 (range_one 338
    lg00SegLow_338) (range_one 339 lg00SegLow_339))) (range_join 342 (range_join 341 (range_one 340
    lg00SegLow_340) (range_one 341 lg00SegLow_341)) (range_join 343 (range_one 342 lg00SegLow_342)
    (range_one 343 lg00SegLow_343)))) (range_join 348 (range_join 346 (range_join 345 (range_one
    344 lg00SegLow_344) (range_one 345 lg00SegLow_345)) (range_join 347 (range_one 346
    lg00SegLow_346) (range_one 347 lg00SegLow_347))) (range_join 350 (range_join 349 (range_one 348
    lg00SegLow_348) (range_one 349 lg00SegLow_349)) (range_join 351 (range_one 350 lg00SegLow_350)
    (range_one 351 lg00SegLow_351)))))) (range_join 368 (range_join 360 (range_join 356 (range_join
    354 (range_join 353 (range_one 352 lg00SegLow_352) (range_one 353 lg00SegLow_353)) (range_join
    355 (range_one 354 lg00SegLow_354) (range_one 355 lg00SegLow_355))) (range_join 358 (range_join
    357 (range_one 356 lg00SegLow_356) (range_one 357 lg00SegLow_357)) (range_join 359 (range_one
    358 lg00SegLow_358) (range_one 359 lg00SegLow_359)))) (range_join 364 (range_join 362
    (range_join 361 (range_one 360 lg00SegLow_360) (range_one 361 lg00SegLow_361)) (range_join 363
    (range_one 362 lg00SegLow_362) (range_one 363 lg00SegLow_363))) (range_join 366 (range_join 365
    (range_one 364 lg00SegLow_364) (range_one 365 lg00SegLow_365)) (range_join 367 (range_one 366
    lg00SegLow_366) (range_one 367 lg00SegLow_367))))) (range_join 376 (range_join 372 (range_join
    370 (range_join 369 (range_one 368 lg00SegLow_368) (range_one 369 lg00SegLow_369)) (range_join
    371 (range_one 370 lg00SegLow_370) (range_one 371 lg00SegLow_371))) (range_join 374 (range_join
    373 (range_one 372 lg00SegLow_372) (range_one 373 lg00SegLow_373)) (range_join 375 (range_one
    374 lg00SegLow_374) (range_one 375 lg00SegLow_375)))) (range_join 380 (range_join 378
    (range_join 377 (range_one 376 lg00SegLow_376) (range_one 377 lg00SegLow_377)) (range_join 379
    (range_one 378 lg00SegLow_378) (range_one 379 lg00SegLow_379))) (range_join 382 (range_join 381
    (range_one 380 lg00SegLow_380) (range_one 381 lg00SegLow_381)) (range_join 383 (range_one 382
    lg00SegLow_382) (range_one 383 lg00SegLow_383))))))))

theorem lg00SegsOkLow_3 :
    ∀ j, 384 ≤ j → j < 512 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 448 (range_join 416 (range_join 400 (range_join 392 (range_join 388 (range_join 386
    (range_join 385 (range_one 384 lg00SegLow_384) (range_one 385 lg00SegLow_385)) (range_join 387
    (range_one 386 lg00SegLow_386) (range_one 387 lg00SegLow_387))) (range_join 390 (range_join 389
    (range_one 388 lg00SegLow_388) (range_one 389 lg00SegLow_389)) (range_join 391 (range_one 390
    lg00SegLow_390) (range_one 391 lg00SegLow_391)))) (range_join 396 (range_join 394 (range_join
    393 (range_one 392 lg00SegLow_392) (range_one 393 lg00SegLow_393)) (range_join 395 (range_one
    394 lg00SegLow_394) (range_one 395 lg00SegLow_395))) (range_join 398 (range_join 397 (range_one
    396 lg00SegLow_396) (range_one 397 lg00SegLow_397)) (range_join 399 (range_one 398
    lg00SegLow_398) (range_one 399 lg00SegLow_399))))) (range_join 408 (range_join 404 (range_join
    402 (range_join 401 (range_one 400 lg00SegLow_400) (range_one 401 lg00SegLow_401)) (range_join
    403 (range_one 402 lg00SegLow_402) (range_one 403 lg00SegLow_403))) (range_join 406 (range_join
    405 (range_one 404 lg00SegLow_404) (range_one 405 lg00SegLow_405)) (range_join 407 (range_one
    406 lg00SegLow_406) (range_one 407 lg00SegLow_407)))) (range_join 412 (range_join 410
    (range_join 409 (range_one 408 lg00SegLow_408) (range_one 409 lg00SegLow_409)) (range_join 411
    (range_one 410 lg00SegLow_410) (range_one 411 lg00SegLow_411))) (range_join 414 (range_join 413
    (range_one 412 lg00SegLow_412) (range_one 413 lg00SegLow_413)) (range_join 415 (range_one 414
    lg00SegLow_414) (range_one 415 lg00SegLow_415)))))) (range_join 432 (range_join 424 (range_join
    420 (range_join 418 (range_join 417 (range_one 416 lg00SegLow_416) (range_one 417
    lg00SegLow_417)) (range_join 419 (range_one 418 lg00SegLow_418) (range_one 419
    lg00SegLow_419))) (range_join 422 (range_join 421 (range_one 420 lg00SegLow_420) (range_one 421
    lg00SegLow_421)) (range_join 423 (range_one 422 lg00SegLow_422) (range_one 423
    lg00SegLow_423)))) (range_join 428 (range_join 426 (range_join 425 (range_one 424
    lg00SegLow_424) (range_one 425 lg00SegLow_425)) (range_join 427 (range_one 426 lg00SegLow_426)
    (range_one 427 lg00SegLow_427))) (range_join 430 (range_join 429 (range_one 428 lg00SegLow_428)
    (range_one 429 lg00SegLow_429)) (range_join 431 (range_one 430 lg00SegLow_430) (range_one 431
    lg00SegLow_431))))) (range_join 440 (range_join 436 (range_join 434 (range_join 433 (range_one
    432 lg00SegLow_432) (range_one 433 lg00SegLow_433)) (range_join 435 (range_one 434
    lg00SegLow_434) (range_one 435 lg00SegLow_435))) (range_join 438 (range_join 437 (range_one 436
    lg00SegLow_436) (range_one 437 lg00SegLow_437)) (range_join 439 (range_one 438 lg00SegLow_438)
    (range_one 439 lg00SegLow_439)))) (range_join 444 (range_join 442 (range_join 441 (range_one
    440 lg00SegLow_440) (range_one 441 lg00SegLow_441)) (range_join 443 (range_one 442
    lg00SegLow_442) (range_one 443 lg00SegLow_443))) (range_join 446 (range_join 445 (range_one 444
    lg00SegLow_444) (range_one 445 lg00SegLow_445)) (range_join 447 (range_one 446 lg00SegLow_446)
    (range_one 447 lg00SegLow_447))))))) (range_join 480 (range_join 464 (range_join 456
    (range_join 452 (range_join 450 (range_join 449 (range_one 448 lg00SegLow_448) (range_one 449
    lg00SegLow_449)) (range_join 451 (range_one 450 lg00SegLow_450) (range_one 451
    lg00SegLow_451))) (range_join 454 (range_join 453 (range_one 452 lg00SegLow_452) (range_one 453
    lg00SegLow_453)) (range_join 455 (range_one 454 lg00SegLow_454) (range_one 455
    lg00SegLow_455)))) (range_join 460 (range_join 458 (range_join 457 (range_one 456
    lg00SegLow_456) (range_one 457 lg00SegLow_457)) (range_join 459 (range_one 458 lg00SegLow_458)
    (range_one 459 lg00SegLow_459))) (range_join 462 (range_join 461 (range_one 460 lg00SegLow_460)
    (range_one 461 lg00SegLow_461)) (range_join 463 (range_one 462 lg00SegLow_462) (range_one 463
    lg00SegLow_463))))) (range_join 472 (range_join 468 (range_join 466 (range_join 465 (range_one
    464 lg00SegLow_464) (range_one 465 lg00SegLow_465)) (range_join 467 (range_one 466
    lg00SegLow_466) (range_one 467 lg00SegLow_467))) (range_join 470 (range_join 469 (range_one 468
    lg00SegLow_468) (range_one 469 lg00SegLow_469)) (range_join 471 (range_one 470 lg00SegLow_470)
    (range_one 471 lg00SegLow_471)))) (range_join 476 (range_join 474 (range_join 473 (range_one
    472 lg00SegLow_472) (range_one 473 lg00SegLow_473)) (range_join 475 (range_one 474
    lg00SegLow_474) (range_one 475 lg00SegLow_475))) (range_join 478 (range_join 477 (range_one 476
    lg00SegLow_476) (range_one 477 lg00SegLow_477)) (range_join 479 (range_one 478 lg00SegLow_478)
    (range_one 479 lg00SegLow_479)))))) (range_join 496 (range_join 488 (range_join 484 (range_join
    482 (range_join 481 (range_one 480 lg00SegLow_480) (range_one 481 lg00SegLow_481)) (range_join
    483 (range_one 482 lg00SegLow_482) (range_one 483 lg00SegLow_483))) (range_join 486 (range_join
    485 (range_one 484 lg00SegLow_484) (range_one 485 lg00SegLow_485)) (range_join 487 (range_one
    486 lg00SegLow_486) (range_one 487 lg00SegLow_487)))) (range_join 492 (range_join 490
    (range_join 489 (range_one 488 lg00SegLow_488) (range_one 489 lg00SegLow_489)) (range_join 491
    (range_one 490 lg00SegLow_490) (range_one 491 lg00SegLow_491))) (range_join 494 (range_join 493
    (range_one 492 lg00SegLow_492) (range_one 493 lg00SegLow_493)) (range_join 495 (range_one 494
    lg00SegLow_494) (range_one 495 lg00SegLow_495))))) (range_join 504 (range_join 500 (range_join
    498 (range_join 497 (range_one 496 lg00SegLow_496) (range_one 497 lg00SegLow_497)) (range_join
    499 (range_one 498 lg00SegLow_498) (range_one 499 lg00SegLow_499))) (range_join 502 (range_join
    501 (range_one 500 lg00SegLow_500) (range_one 501 lg00SegLow_501)) (range_join 503 (range_one
    502 lg00SegLow_502) (range_one 503 lg00SegLow_503)))) (range_join 508 (range_join 506
    (range_join 505 (range_one 504 lg00SegLow_504) (range_one 505 lg00SegLow_505)) (range_join 507
    (range_one 506 lg00SegLow_506) (range_one 507 lg00SegLow_507))) (range_join 510 (range_join 509
    (range_one 508 lg00SegLow_508) (range_one 509 lg00SegLow_509)) (range_join 511 (range_one 510
    lg00SegLow_510) (range_one 511 lg00SegLow_511))))))))

theorem lg00SegsOkLow_4 :
    ∀ j, 512 ≤ j → j < 640 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 576 (range_join 544 (range_join 528 (range_join 520 (range_join 516 (range_join 514
    (range_join 513 (range_one 512 lg00SegLow_512) (range_one 513 lg00SegLow_513)) (range_join 515
    (range_one 514 lg00SegLow_514) (range_one 515 lg00SegLow_515))) (range_join 518 (range_join 517
    (range_one 516 lg00SegLow_516) (range_one 517 lg00SegLow_517)) (range_join 519 (range_one 518
    lg00SegLow_518) (range_one 519 lg00SegLow_519)))) (range_join 524 (range_join 522 (range_join
    521 (range_one 520 lg00SegLow_520) (range_one 521 lg00SegLow_521)) (range_join 523 (range_one
    522 lg00SegLow_522) (range_one 523 lg00SegLow_523))) (range_join 526 (range_join 525 (range_one
    524 lg00SegLow_524) (range_one 525 lg00SegLow_525)) (range_join 527 (range_one 526
    lg00SegLow_526) (range_one 527 lg00SegLow_527))))) (range_join 536 (range_join 532 (range_join
    530 (range_join 529 (range_one 528 lg00SegLow_528) (range_one 529 lg00SegLow_529)) (range_join
    531 (range_one 530 lg00SegLow_530) (range_one 531 lg00SegLow_531))) (range_join 534 (range_join
    533 (range_one 532 lg00SegLow_532) (range_one 533 lg00SegLow_533)) (range_join 535 (range_one
    534 lg00SegLow_534) (range_one 535 lg00SegLow_535)))) (range_join 540 (range_join 538
    (range_join 537 (range_one 536 lg00SegLow_536) (range_one 537 lg00SegLow_537)) (range_join 539
    (range_one 538 lg00SegLow_538) (range_one 539 lg00SegLow_539))) (range_join 542 (range_join 541
    (range_one 540 lg00SegLow_540) (range_one 541 lg00SegLow_541)) (range_join 543 (range_one 542
    lg00SegLow_542) (range_one 543 lg00SegLow_543)))))) (range_join 560 (range_join 552 (range_join
    548 (range_join 546 (range_join 545 (range_one 544 lg00SegLow_544) (range_one 545
    lg00SegLow_545)) (range_join 547 (range_one 546 lg00SegLow_546) (range_one 547
    lg00SegLow_547))) (range_join 550 (range_join 549 (range_one 548 lg00SegLow_548) (range_one 549
    lg00SegLow_549)) (range_join 551 (range_one 550 lg00SegLow_550) (range_one 551
    lg00SegLow_551)))) (range_join 556 (range_join 554 (range_join 553 (range_one 552
    lg00SegLow_552) (range_one 553 lg00SegLow_553)) (range_join 555 (range_one 554 lg00SegLow_554)
    (range_one 555 lg00SegLow_555))) (range_join 558 (range_join 557 (range_one 556 lg00SegLow_556)
    (range_one 557 lg00SegLow_557)) (range_join 559 (range_one 558 lg00SegLow_558) (range_one 559
    lg00SegLow_559))))) (range_join 568 (range_join 564 (range_join 562 (range_join 561 (range_one
    560 lg00SegLow_560) (range_one 561 lg00SegLow_561)) (range_join 563 (range_one 562
    lg00SegLow_562) (range_one 563 lg00SegLow_563))) (range_join 566 (range_join 565 (range_one 564
    lg00SegLow_564) (range_one 565 lg00SegLow_565)) (range_join 567 (range_one 566 lg00SegLow_566)
    (range_one 567 lg00SegLow_567)))) (range_join 572 (range_join 570 (range_join 569 (range_one
    568 lg00SegLow_568) (range_one 569 lg00SegLow_569)) (range_join 571 (range_one 570
    lg00SegLow_570) (range_one 571 lg00SegLow_571))) (range_join 574 (range_join 573 (range_one 572
    lg00SegLow_572) (range_one 573 lg00SegLow_573)) (range_join 575 (range_one 574 lg00SegLow_574)
    (range_one 575 lg00SegLow_575))))))) (range_join 608 (range_join 592 (range_join 584
    (range_join 580 (range_join 578 (range_join 577 (range_one 576 lg00SegLow_576) (range_one 577
    lg00SegLow_577)) (range_join 579 (range_one 578 lg00SegLow_578) (range_one 579
    lg00SegLow_579))) (range_join 582 (range_join 581 (range_one 580 lg00SegLow_580) (range_one 581
    lg00SegLow_581)) (range_join 583 (range_one 582 lg00SegLow_582) (range_one 583
    lg00SegLow_583)))) (range_join 588 (range_join 586 (range_join 585 (range_one 584
    lg00SegLow_584) (range_one 585 lg00SegLow_585)) (range_join 587 (range_one 586 lg00SegLow_586)
    (range_one 587 lg00SegLow_587))) (range_join 590 (range_join 589 (range_one 588 lg00SegLow_588)
    (range_one 589 lg00SegLow_589)) (range_join 591 (range_one 590 lg00SegLow_590) (range_one 591
    lg00SegLow_591))))) (range_join 600 (range_join 596 (range_join 594 (range_join 593 (range_one
    592 lg00SegLow_592) (range_one 593 lg00SegLow_593)) (range_join 595 (range_one 594
    lg00SegLow_594) (range_one 595 lg00SegLow_595))) (range_join 598 (range_join 597 (range_one 596
    lg00SegLow_596) (range_one 597 lg00SegLow_597)) (range_join 599 (range_one 598 lg00SegLow_598)
    (range_one 599 lg00SegLow_599)))) (range_join 604 (range_join 602 (range_join 601 (range_one
    600 lg00SegLow_600) (range_one 601 lg00SegLow_601)) (range_join 603 (range_one 602
    lg00SegLow_602) (range_one 603 lg00SegLow_603))) (range_join 606 (range_join 605 (range_one 604
    lg00SegLow_604) (range_one 605 lg00SegLow_605)) (range_join 607 (range_one 606 lg00SegLow_606)
    (range_one 607 lg00SegLow_607)))))) (range_join 624 (range_join 616 (range_join 612 (range_join
    610 (range_join 609 (range_one 608 lg00SegLow_608) (range_one 609 lg00SegLow_609)) (range_join
    611 (range_one 610 lg00SegLow_610) (range_one 611 lg00SegLow_611))) (range_join 614 (range_join
    613 (range_one 612 lg00SegLow_612) (range_one 613 lg00SegLow_613)) (range_join 615 (range_one
    614 lg00SegLow_614) (range_one 615 lg00SegLow_615)))) (range_join 620 (range_join 618
    (range_join 617 (range_one 616 lg00SegLow_616) (range_one 617 lg00SegLow_617)) (range_join 619
    (range_one 618 lg00SegLow_618) (range_one 619 lg00SegLow_619))) (range_join 622 (range_join 621
    (range_one 620 lg00SegLow_620) (range_one 621 lg00SegLow_621)) (range_join 623 (range_one 622
    lg00SegLow_622) (range_one 623 lg00SegLow_623))))) (range_join 632 (range_join 628 (range_join
    626 (range_join 625 (range_one 624 lg00SegLow_624) (range_one 625 lg00SegLow_625)) (range_join
    627 (range_one 626 lg00SegLow_626) (range_one 627 lg00SegLow_627))) (range_join 630 (range_join
    629 (range_one 628 lg00SegLow_628) (range_one 629 lg00SegLow_629)) (range_join 631 (range_one
    630 lg00SegLow_630) (range_one 631 lg00SegLow_631)))) (range_join 636 (range_join 634
    (range_join 633 (range_one 632 lg00SegLow_632) (range_one 633 lg00SegLow_633)) (range_join 635
    (range_one 634 lg00SegLow_634) (range_one 635 lg00SegLow_635))) (range_join 638 (range_join 637
    (range_one 636 lg00SegLow_636) (range_one 637 lg00SegLow_637)) (range_join 639 (range_one 638
    lg00SegLow_638) (range_one 639 lg00SegLow_639))))))))

theorem lg00SegsOkLow_5 :
    ∀ j, 640 ≤ j → j < 768 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 704 (range_join 672 (range_join 656 (range_join 648 (range_join 644 (range_join 642
    (range_join 641 (range_one 640 lg00SegLow_640) (range_one 641 lg00SegLow_641)) (range_join 643
    (range_one 642 lg00SegLow_642) (range_one 643 lg00SegLow_643))) (range_join 646 (range_join 645
    (range_one 644 lg00SegLow_644) (range_one 645 lg00SegLow_645)) (range_join 647 (range_one 646
    lg00SegLow_646) (range_one 647 lg00SegLow_647)))) (range_join 652 (range_join 650 (range_join
    649 (range_one 648 lg00SegLow_648) (range_one 649 lg00SegLow_649)) (range_join 651 (range_one
    650 lg00SegLow_650) (range_one 651 lg00SegLow_651))) (range_join 654 (range_join 653 (range_one
    652 lg00SegLow_652) (range_one 653 lg00SegLow_653)) (range_join 655 (range_one 654
    lg00SegLow_654) (range_one 655 lg00SegLow_655))))) (range_join 664 (range_join 660 (range_join
    658 (range_join 657 (range_one 656 lg00SegLow_656) (range_one 657 lg00SegLow_657)) (range_join
    659 (range_one 658 lg00SegLow_658) (range_one 659 lg00SegLow_659))) (range_join 662 (range_join
    661 (range_one 660 lg00SegLow_660) (range_one 661 lg00SegLow_661)) (range_join 663 (range_one
    662 lg00SegLow_662) (range_one 663 lg00SegLow_663)))) (range_join 668 (range_join 666
    (range_join 665 (range_one 664 lg00SegLow_664) (range_one 665 lg00SegLow_665)) (range_join 667
    (range_one 666 lg00SegLow_666) (range_one 667 lg00SegLow_667))) (range_join 670 (range_join 669
    (range_one 668 lg00SegLow_668) (range_one 669 lg00SegLow_669)) (range_join 671 (range_one 670
    lg00SegLow_670) (range_one 671 lg00SegLow_671)))))) (range_join 688 (range_join 680 (range_join
    676 (range_join 674 (range_join 673 (range_one 672 lg00SegLow_672) (range_one 673
    lg00SegLow_673)) (range_join 675 (range_one 674 lg00SegLow_674) (range_one 675
    lg00SegLow_675))) (range_join 678 (range_join 677 (range_one 676 lg00SegLow_676) (range_one 677
    lg00SegLow_677)) (range_join 679 (range_one 678 lg00SegLow_678) (range_one 679
    lg00SegLow_679)))) (range_join 684 (range_join 682 (range_join 681 (range_one 680
    lg00SegLow_680) (range_one 681 lg00SegLow_681)) (range_join 683 (range_one 682 lg00SegLow_682)
    (range_one 683 lg00SegLow_683))) (range_join 686 (range_join 685 (range_one 684 lg00SegLow_684)
    (range_one 685 lg00SegLow_685)) (range_join 687 (range_one 686 lg00SegLow_686) (range_one 687
    lg00SegLow_687))))) (range_join 696 (range_join 692 (range_join 690 (range_join 689 (range_one
    688 lg00SegLow_688) (range_one 689 lg00SegLow_689)) (range_join 691 (range_one 690
    lg00SegLow_690) (range_one 691 lg00SegLow_691))) (range_join 694 (range_join 693 (range_one 692
    lg00SegLow_692) (range_one 693 lg00SegLow_693)) (range_join 695 (range_one 694 lg00SegLow_694)
    (range_one 695 lg00SegLow_695)))) (range_join 700 (range_join 698 (range_join 697 (range_one
    696 lg00SegLow_696) (range_one 697 lg00SegLow_697)) (range_join 699 (range_one 698
    lg00SegLow_698) (range_one 699 lg00SegLow_699))) (range_join 702 (range_join 701 (range_one 700
    lg00SegLow_700) (range_one 701 lg00SegLow_701)) (range_join 703 (range_one 702 lg00SegLow_702)
    (range_one 703 lg00SegLow_703))))))) (range_join 736 (range_join 720 (range_join 712
    (range_join 708 (range_join 706 (range_join 705 (range_one 704 lg00SegLow_704) (range_one 705
    lg00SegLow_705)) (range_join 707 (range_one 706 lg00SegLow_706) (range_one 707
    lg00SegLow_707))) (range_join 710 (range_join 709 (range_one 708 lg00SegLow_708) (range_one 709
    lg00SegLow_709)) (range_join 711 (range_one 710 lg00SegLow_710) (range_one 711
    lg00SegLow_711)))) (range_join 716 (range_join 714 (range_join 713 (range_one 712
    lg00SegLow_712) (range_one 713 lg00SegLow_713)) (range_join 715 (range_one 714 lg00SegLow_714)
    (range_one 715 lg00SegLow_715))) (range_join 718 (range_join 717 (range_one 716 lg00SegLow_716)
    (range_one 717 lg00SegLow_717)) (range_join 719 (range_one 718 lg00SegLow_718) (range_one 719
    lg00SegLow_719))))) (range_join 728 (range_join 724 (range_join 722 (range_join 721 (range_one
    720 lg00SegLow_720) (range_one 721 lg00SegLow_721)) (range_join 723 (range_one 722
    lg00SegLow_722) (range_one 723 lg00SegLow_723))) (range_join 726 (range_join 725 (range_one 724
    lg00SegLow_724) (range_one 725 lg00SegLow_725)) (range_join 727 (range_one 726 lg00SegLow_726)
    (range_one 727 lg00SegLow_727)))) (range_join 732 (range_join 730 (range_join 729 (range_one
    728 lg00SegLow_728) (range_one 729 lg00SegLow_729)) (range_join 731 (range_one 730
    lg00SegLow_730) (range_one 731 lg00SegLow_731))) (range_join 734 (range_join 733 (range_one 732
    lg00SegLow_732) (range_one 733 lg00SegLow_733)) (range_join 735 (range_one 734 lg00SegLow_734)
    (range_one 735 lg00SegLow_735)))))) (range_join 752 (range_join 744 (range_join 740 (range_join
    738 (range_join 737 (range_one 736 lg00SegLow_736) (range_one 737 lg00SegLow_737)) (range_join
    739 (range_one 738 lg00SegLow_738) (range_one 739 lg00SegLow_739))) (range_join 742 (range_join
    741 (range_one 740 lg00SegLow_740) (range_one 741 lg00SegLow_741)) (range_join 743 (range_one
    742 lg00SegLow_742) (range_one 743 lg00SegLow_743)))) (range_join 748 (range_join 746
    (range_join 745 (range_one 744 lg00SegLow_744) (range_one 745 lg00SegLow_745)) (range_join 747
    (range_one 746 lg00SegLow_746) (range_one 747 lg00SegLow_747))) (range_join 750 (range_join 749
    (range_one 748 lg00SegLow_748) (range_one 749 lg00SegLow_749)) (range_join 751 (range_one 750
    lg00SegLow_750) (range_one 751 lg00SegLow_751))))) (range_join 760 (range_join 756 (range_join
    754 (range_join 753 (range_one 752 lg00SegLow_752) (range_one 753 lg00SegLow_753)) (range_join
    755 (range_one 754 lg00SegLow_754) (range_one 755 lg00SegLow_755))) (range_join 758 (range_join
    757 (range_one 756 lg00SegLow_756) (range_one 757 lg00SegLow_757)) (range_join 759 (range_one
    758 lg00SegLow_758) (range_one 759 lg00SegLow_759)))) (range_join 764 (range_join 762
    (range_join 761 (range_one 760 lg00SegLow_760) (range_one 761 lg00SegLow_761)) (range_join 763
    (range_one 762 lg00SegLow_762) (range_one 763 lg00SegLow_763))) (range_join 766 (range_join 765
    (range_one 764 lg00SegLow_764) (range_one 765 lg00SegLow_765)) (range_join 767 (range_one 766
    lg00SegLow_766) (range_one 767 lg00SegLow_767))))))))

theorem lg00SegsOkLow_6 :
    ∀ j, 768 ≤ j → j < 896 → lg00CkptLow.segOk 2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit
      lg00Cert.weight lg00Cert.cfgLow lg00Cert.piEnc j = true :=
  (range_join 832 (range_join 800 (range_join 784 (range_join 776 (range_join 772 (range_join 770
    (range_join 769 (range_one 768 lg00SegLow_768) (range_one 769 lg00SegLow_769)) (range_join 771
    (range_one 770 lg00SegLow_770) (range_one 771 lg00SegLow_771))) (range_join 774 (range_join 773
    (range_one 772 lg00SegLow_772) (range_one 773 lg00SegLow_773)) (range_join 775 (range_one 774
    lg00SegLow_774) (range_one 775 lg00SegLow_775)))) (range_join 780 (range_join 778 (range_join
    777 (range_one 776 lg00SegLow_776) (range_one 777 lg00SegLow_777)) (range_join 779 (range_one
    778 lg00SegLow_778) (range_one 779 lg00SegLow_779))) (range_join 782 (range_join 781 (range_one
    780 lg00SegLow_780) (range_one 781 lg00SegLow_781)) (range_join 783 (range_one 782
    lg00SegLow_782) (range_one 783 lg00SegLow_783))))) (range_join 792 (range_join 788 (range_join
    786 (range_join 785 (range_one 784 lg00SegLow_784) (range_one 785 lg00SegLow_785)) (range_join
    787 (range_one 786 lg00SegLow_786) (range_one 787 lg00SegLow_787))) (range_join 790 (range_join
    789 (range_one 788 lg00SegLow_788) (range_one 789 lg00SegLow_789)) (range_join 791 (range_one
    790 lg00SegLow_790) (range_one 791 lg00SegLow_791)))) (range_join 796 (range_join 794
    (range_join 793 (range_one 792 lg00SegLow_792) (range_one 793 lg00SegLow_793)) (range_join 795
    (range_one 794 lg00SegLow_794) (range_one 795 lg00SegLow_795))) (range_join 798 (range_join 797
    (range_one 796 lg00SegLow_796) (range_one 797 lg00SegLow_797)) (range_join 799 (range_one 798
    lg00SegLow_798) (range_one 799 lg00SegLow_799)))))) (range_join 816 (range_join 808 (range_join
    804 (range_join 802 (range_join 801 (range_one 800 lg00SegLow_800) (range_one 801
    lg00SegLow_801)) (range_join 803 (range_one 802 lg00SegLow_802) (range_one 803
    lg00SegLow_803))) (range_join 806 (range_join 805 (range_one 804 lg00SegLow_804) (range_one 805
    lg00SegLow_805)) (range_join 807 (range_one 806 lg00SegLow_806) (range_one 807
    lg00SegLow_807)))) (range_join 812 (range_join 810 (range_join 809 (range_one 808
    lg00SegLow_808) (range_one 809 lg00SegLow_809)) (range_join 811 (range_one 810 lg00SegLow_810)
    (range_one 811 lg00SegLow_811))) (range_join 814 (range_join 813 (range_one 812 lg00SegLow_812)
    (range_one 813 lg00SegLow_813)) (range_join 815 (range_one 814 lg00SegLow_814) (range_one 815
    lg00SegLow_815))))) (range_join 824 (range_join 820 (range_join 818 (range_join 817 (range_one
    816 lg00SegLow_816) (range_one 817 lg00SegLow_817)) (range_join 819 (range_one 818
    lg00SegLow_818) (range_one 819 lg00SegLow_819))) (range_join 822 (range_join 821 (range_one 820
    lg00SegLow_820) (range_one 821 lg00SegLow_821)) (range_join 823 (range_one 822 lg00SegLow_822)
    (range_one 823 lg00SegLow_823)))) (range_join 828 (range_join 826 (range_join 825 (range_one
    824 lg00SegLow_824) (range_one 825 lg00SegLow_825)) (range_join 827 (range_one 826
    lg00SegLow_826) (range_one 827 lg00SegLow_827))) (range_join 830 (range_join 829 (range_one 828
    lg00SegLow_828) (range_one 829 lg00SegLow_829)) (range_join 831 (range_one 830 lg00SegLow_830)
    (range_one 831 lg00SegLow_831))))))) (range_join 864 (range_join 848 (range_join 840
    (range_join 836 (range_join 834 (range_join 833 (range_one 832 lg00SegLow_832) (range_one 833
    lg00SegLow_833)) (range_join 835 (range_one 834 lg00SegLow_834) (range_one 835
    lg00SegLow_835))) (range_join 838 (range_join 837 (range_one 836 lg00SegLow_836) (range_one 837
    lg00SegLow_837)) (range_join 839 (range_one 838 lg00SegLow_838) (range_one 839
    lg00SegLow_839)))) (range_join 844 (range_join 842 (range_join 841 (range_one 840
    lg00SegLow_840) (range_one 841 lg00SegLow_841)) (range_join 843 (range_one 842 lg00SegLow_842)
    (range_one 843 lg00SegLow_843))) (range_join 846 (range_join 845 (range_one 844 lg00SegLow_844)
    (range_one 845 lg00SegLow_845)) (range_join 847 (range_one 846 lg00SegLow_846) (range_one 847
    lg00SegLow_847))))) (range_join 856 (range_join 852 (range_join 850 (range_join 849 (range_one
    848 lg00SegLow_848) (range_one 849 lg00SegLow_849)) (range_join 851 (range_one 850
    lg00SegLow_850) (range_one 851 lg00SegLow_851))) (range_join 854 (range_join 853 (range_one 852
    lg00SegLow_852) (range_one 853 lg00SegLow_853)) (range_join 855 (range_one 854 lg00SegLow_854)
    (range_one 855 lg00SegLow_855)))) (range_join 860 (range_join 858 (range_join 857 (range_one
    856 lg00SegLow_856) (range_one 857 lg00SegLow_857)) (range_join 859 (range_one 858
    lg00SegLow_858) (range_one 859 lg00SegLow_859))) (range_join 862 (range_join 861 (range_one 860
    lg00SegLow_860) (range_one 861 lg00SegLow_861)) (range_join 863 (range_one 862 lg00SegLow_862)
    (range_one 863 lg00SegLow_863)))))) (range_join 880 (range_join 872 (range_join 868 (range_join
    866 (range_join 865 (range_one 864 lg00SegLow_864) (range_one 865 lg00SegLow_865)) (range_join
    867 (range_one 866 lg00SegLow_866) (range_one 867 lg00SegLow_867))) (range_join 870 (range_join
    869 (range_one 868 lg00SegLow_868) (range_one 869 lg00SegLow_869)) (range_join 871 (range_one
    870 lg00SegLow_870) (range_one 871 lg00SegLow_871)))) (range_join 876 (range_join 874
    (range_join 873 (range_one 872 lg00SegLow_872) (range_one 873 lg00SegLow_873)) (range_join 875
    (range_one 874 lg00SegLow_874) (range_one 875 lg00SegLow_875))) (range_join 878 (range_join 877
    (range_one 876 lg00SegLow_876) (range_one 877 lg00SegLow_877)) (range_join 879 (range_one 878
    lg00SegLow_878) (range_one 879 lg00SegLow_879))))) (range_join 888 (range_join 884 (range_join
    882 (range_join 881 (range_one 880 lg00SegLow_880) (range_one 881 lg00SegLow_881)) (range_join
    883 (range_one 882 lg00SegLow_882) (range_one 883 lg00SegLow_883))) (range_join 886 (range_join
    885 (range_one 884 lg00SegLow_884) (range_one 885 lg00SegLow_885)) (range_join 887 (range_one
    886 lg00SegLow_886) (range_one 887 lg00SegLow_887)))) (range_join 892 (range_join 890
    (range_join 889 (range_one 888 lg00SegLow_888) (range_one 889 lg00SegLow_889)) (range_join 891
    (range_one 890 lg00SegLow_890) (range_one 891 lg00SegLow_891))) (range_join 894 (range_join 893
    (range_one 892 lg00SegLow_892) (range_one 893 lg00SegLow_893)) (range_join 895 (range_one 894
    lg00SegLow_894) (range_one 895 lg00SegLow_895))))))))

end KAM.LG00Cert
