/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.Jet
public import KAM.CertificateSharp.Kernel.SegDefs
public import KAM.LG00Cert.Full.P0
public import KAM.LG00Cert.Full.P1
public import KAM.LG00Cert.Full.P2
public import KAM.LG00Cert.Full.P3
public import KAM.LG00Cert.Full.K0

/-!
# LG00 cfgFull checkpoint lists, part 1 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

noncomputable def lg00LedgerFull_5 : List (ℕ × (CertModel LGF × LGF)) :=
  [(4347, lg00LFull_4347), (4349, lg00LFull_4349), (4351, lg00LFull_4351), (4376, lg00LFull_4376),
    (4378, lg00LFull_4378), (4380, lg00LFull_4380), (4405, lg00LFull_4405), (4406, lg00LFull_4406),
    (4407, lg00LFull_4407), (4408, lg00LFull_4408), (4421, lg00LFull_4421), (4422, lg00LFull_4422),
    (4423, lg00LFull_4423), (4424, lg00LFull_4424), (4437, lg00LFull_4437), (4438, lg00LFull_4438),
    (4439, lg00LFull_4439), (4452, lg00LFull_4452), (4453, lg00LFull_4453), (4454, lg00LFull_4454),
    (4467, lg00LFull_4467), (4468, lg00LFull_4468), (4469, lg00LFull_4469), (4482, lg00LFull_4482),
    (4483, lg00LFull_4483), (4484, lg00LFull_4484), (4485, lg00LFull_4485), (4521, lg00LFull_4521),
    (4522, lg00LFull_4522), (4523, lg00LFull_4523), (4524, lg00LFull_4524), (4558, lg00LFull_4558),
    (4559, lg00LFull_4559), (4560, lg00LFull_4560), (4561, lg00LFull_4561), (4563, lg00LFull_4563),
    (4565, lg00LFull_4565), (4590, lg00LFull_4590), (4592, lg00LFull_4592), (4594, lg00LFull_4594),
    (4619, lg00LFull_4619), (4620, lg00LFull_4620), (4621, lg00LFull_4621), (4622, lg00LFull_4622),
    (4635, lg00LFull_4635), (4636, lg00LFull_4636), (4637, lg00LFull_4637), (4638, lg00LFull_4638),
    (4651, lg00LFull_4651), (4652, lg00LFull_4652), (4653, lg00LFull_4653), (4666, lg00LFull_4666),
    (4667, lg00LFull_4667), (4668, lg00LFull_4668), (4681, lg00LFull_4681), (4682, lg00LFull_4682),
    (4684, lg00LFull_4684), (4686, lg00LFull_4686), (4711, lg00LFull_4711), (4713, lg00LFull_4713),
    (4715, lg00LFull_4715), (4740, lg00LFull_4740), (4741, lg00LFull_4741), (4742, lg00LFull_4742),
    (4743, lg00LFull_4743), (4756, lg00LFull_4756), (4757, lg00LFull_4757), (4758, lg00LFull_4758),
    (4759, lg00LFull_4759), (4772, lg00LFull_4772), (4773, lg00LFull_4773), (4774, lg00LFull_4774),
    (4787, lg00LFull_4787), (4788, lg00LFull_4788), (4789, lg00LFull_4789), (4802, lg00LFull_4802),
    (4803, lg00LFull_4803), (4804, lg00LFull_4804), (4817, lg00LFull_4817), (4818, lg00LFull_4818),
    (4820, lg00LFull_4820), (4822, lg00LFull_4822), (4847, lg00LFull_4847), (4849, lg00LFull_4849),
    (4851, lg00LFull_4851), (4876, lg00LFull_4876), (4877, lg00LFull_4877), (4878, lg00LFull_4878),
    (4879, lg00LFull_4879), (4892, lg00LFull_4892), (4893, lg00LFull_4893), (4894, lg00LFull_4894),
    (4895, lg00LFull_4895), (4908, lg00LFull_4908), (4909, lg00LFull_4909), (4910, lg00LFull_4910),
    (4923, lg00LFull_4923), (4924, lg00LFull_4924), (4925, lg00LFull_4925), (4938, lg00LFull_4938),
    (4939, lg00LFull_4939), (4940, lg00LFull_4940), (4953, lg00LFull_4953), (4954, lg00LFull_4954),
    (4956, lg00LFull_4956), (4958, lg00LFull_4958), (4983, lg00LFull_4983), (4985, lg00LFull_4985),
    (4987, lg00LFull_4987), (5012, lg00LFull_5012), (5013, lg00LFull_5013), (5014, lg00LFull_5014),
    (5015, lg00LFull_5015), (5028, lg00LFull_5028), (5029, lg00LFull_5029), (5030, lg00LFull_5030),
    (5031, lg00LFull_5031), (5044, lg00LFull_5044), (5045, lg00LFull_5045), (5046, lg00LFull_5046),
    (5059, lg00LFull_5059), (5060, lg00LFull_5060), (5061, lg00LFull_5061), (5074, lg00LFull_5074),
    (5075, lg00LFull_5075), (5076, lg00LFull_5076), (5089, lg00LFull_5089), (5090, lg00LFull_5090),
    (5091, lg00LFull_5091), (5092, lg00LFull_5092), (5121, lg00LFull_5121), (5122, lg00LFull_5122),
    (5123, lg00LFull_5123), (5141, lg00LFull_5141), (5142, lg00LFull_5142), (5143, lg00LFull_5143),
    (5144, lg00LFull_5144), (5146, lg00LFull_5146), (5147, lg00LFull_5147), (5148, lg00LFull_5148),
    (5149, lg00LFull_5149), (5150, lg00LFull_5150), (5151, lg00LFull_5151), (5152, lg00LFull_5152),
    (5155, lg00LFull_5155), (5156, lg00LFull_5156), (5158, lg00LFull_5158), (5160, lg00LFull_5160),
    (5185, lg00LFull_5185), (5187, lg00LFull_5187), (5189, lg00LFull_5189), (5214, lg00LFull_5214),
    (5215, lg00LFull_5215), (5216, lg00LFull_5216), (5217, lg00LFull_5217), (5230, lg00LFull_5230),
    (5231, lg00LFull_5231), (5232, lg00LFull_5232), (5233, lg00LFull_5233), (5246, lg00LFull_5246),
    (5247, lg00LFull_5247), (5248, lg00LFull_5248), (5261, lg00LFull_5261), (5262, lg00LFull_5262),
    (5263, lg00LFull_5263), (5276, lg00LFull_5276), (5277, lg00LFull_5277), (5279, lg00LFull_5279),
    (5281, lg00LFull_5281), (5306, lg00LFull_5306), (5308, lg00LFull_5308), (5310, lg00LFull_5310),
    (5335, lg00LFull_5335), (5336, lg00LFull_5336), (5337, lg00LFull_5337), (5338, lg00LFull_5338),
    (5351, lg00LFull_5351), (5352, lg00LFull_5352), (5353, lg00LFull_5353), (5354, lg00LFull_5354),
    (5367, lg00LFull_5367), (5368, lg00LFull_5368), (5369, lg00LFull_5369), (5382, lg00LFull_5382),
    (5383, lg00LFull_5383), (5384, lg00LFull_5384), (5397, lg00LFull_5397), (5398, lg00LFull_5398),
    (5399, lg00LFull_5399), (5412, lg00LFull_5412), (5413, lg00LFull_5413), (5415, lg00LFull_5415),
    (5417, lg00LFull_5417), (5442, lg00LFull_5442), (5444, lg00LFull_5444), (5446, lg00LFull_5446),
    (5471, lg00LFull_5471), (5472, lg00LFull_5472), (5473, lg00LFull_5473), (5474, lg00LFull_5474)]

noncomputable def lg00LedgerFull_6 : List (ℕ × (CertModel LGF × LGF)) :=
  [(5487, lg00LFull_5487), (5488, lg00LFull_5488), (5489, lg00LFull_5489), (5490, lg00LFull_5490),
    (5503, lg00LFull_5503), (5504, lg00LFull_5504), (5505, lg00LFull_5505), (5518, lg00LFull_5518),
    (5519, lg00LFull_5519), (5520, lg00LFull_5520), (5533, lg00LFull_5533), (5534, lg00LFull_5534),
    (5535, lg00LFull_5535), (5548, lg00LFull_5548), (5549, lg00LFull_5549), (5551, lg00LFull_5551),
    (5553, lg00LFull_5553), (5578, lg00LFull_5578), (5580, lg00LFull_5580), (5582, lg00LFull_5582),
    (5607, lg00LFull_5607), (5608, lg00LFull_5608), (5609, lg00LFull_5609), (5610, lg00LFull_5610),
    (5623, lg00LFull_5623), (5624, lg00LFull_5624), (5625, lg00LFull_5625), (5626, lg00LFull_5626),
    (5639, lg00LFull_5639), (5640, lg00LFull_5640), (5641, lg00LFull_5641), (5654, lg00LFull_5654),
    (5655, lg00LFull_5655), (5656, lg00LFull_5656), (5669, lg00LFull_5669), (5670, lg00LFull_5670),
    (5671, lg00LFull_5671), (5684, lg00LFull_5684), (5685, lg00LFull_5685), (5687, lg00LFull_5687),
    (5689, lg00LFull_5689), (5714, lg00LFull_5714), (5716, lg00LFull_5716), (5718, lg00LFull_5718),
    (5743, lg00LFull_5743), (5744, lg00LFull_5744), (5745, lg00LFull_5745), (5746, lg00LFull_5746),
    (5759, lg00LFull_5759), (5760, lg00LFull_5760), (5761, lg00LFull_5761), (5762, lg00LFull_5762),
    (5775, lg00LFull_5775), (5776, lg00LFull_5776), (5777, lg00LFull_5777), (5790, lg00LFull_5790),
    (5791, lg00LFull_5791), (5792, lg00LFull_5792), (5805, lg00LFull_5805), (5806, lg00LFull_5806),
    (5807, lg00LFull_5807), (5820, lg00LFull_5820), (5821, lg00LFull_5821), (5823, lg00LFull_5823),
    (5825, lg00LFull_5825), (5850, lg00LFull_5850), (5852, lg00LFull_5852), (5854, lg00LFull_5854),
    (5879, lg00LFull_5879), (5880, lg00LFull_5880), (5881, lg00LFull_5881), (5882, lg00LFull_5882),
    (5895, lg00LFull_5895), (5896, lg00LFull_5896), (5897, lg00LFull_5897), (5898, lg00LFull_5898),
    (5911, lg00LFull_5911), (5912, lg00LFull_5912), (5913, lg00LFull_5913), (5926, lg00LFull_5926),
    (5927, lg00LFull_5927), (5928, lg00LFull_5928), (5941, lg00LFull_5941), (5942, lg00LFull_5942),
    (5943, lg00LFull_5943), (5956, lg00LFull_5956), (5957, lg00LFull_5957), (5959, lg00LFull_5959),
    (5961, lg00LFull_5961), (5986, lg00LFull_5986), (5988, lg00LFull_5988), (5990, lg00LFull_5990),
    (6015, lg00LFull_6015), (6016, lg00LFull_6016), (6017, lg00LFull_6017), (6018, lg00LFull_6018),
    (6031, lg00LFull_6031), (6032, lg00LFull_6032), (6033, lg00LFull_6033), (6034, lg00LFull_6034),
    (6047, lg00LFull_6047), (6048, lg00LFull_6048), (6049, lg00LFull_6049), (6062, lg00LFull_6062),
    (6063, lg00LFull_6063), (6064, lg00LFull_6064), (6077, lg00LFull_6077), (6078, lg00LFull_6078),
    (6079, lg00LFull_6079), (6092, lg00LFull_6092), (6093, lg00LFull_6093), (6095, lg00LFull_6095),
    (6097, lg00LFull_6097), (6122, lg00LFull_6122), (6124, lg00LFull_6124), (6126, lg00LFull_6126),
    (6151, lg00LFull_6151), (6152, lg00LFull_6152), (6153, lg00LFull_6153), (6154, lg00LFull_6154),
    (6167, lg00LFull_6167), (6168, lg00LFull_6168), (6169, lg00LFull_6169), (6170, lg00LFull_6170),
    (6183, lg00LFull_6183), (6184, lg00LFull_6184), (6185, lg00LFull_6185), (6198, lg00LFull_6198),
    (6199, lg00LFull_6199), (6200, lg00LFull_6200), (6213, lg00LFull_6213), (6214, lg00LFull_6214),
    (6215, lg00LFull_6215), (6228, lg00LFull_6228), (6229, lg00LFull_6229), (6230, lg00LFull_6230),
    (6231, lg00LFull_6231), (6232, lg00LFull_6232), (6291, lg00LFull_6291), (6292, lg00LFull_6292),
    (6293, lg00LFull_6293), (6294, lg00LFull_6294), (6295, lg00LFull_6295), (6340, lg00LFull_6340),
    (6341, lg00LFull_6341), (6343, lg00LFull_6343), (6344, lg00LFull_6344), (6345, lg00LFull_6345),
    (6346, lg00LFull_6346), (6348, lg00LFull_6348), (6349, lg00LFull_6349), (6350, lg00LFull_6350),
    (6351, lg00LFull_6351), (6352, lg00LFull_6352), (6353, lg00LFull_6353), (6357, lg00LFull_6357),
    (6358, lg00LFull_6358), (6360, lg00LFull_6360), (6362, lg00LFull_6362), (6387, lg00LFull_6387),
    (6389, lg00LFull_6389), (6391, lg00LFull_6391), (6416, lg00LFull_6416), (6417, lg00LFull_6417),
    (6418, lg00LFull_6418), (6419, lg00LFull_6419), (6432, lg00LFull_6432), (6433, lg00LFull_6433),
    (6434, lg00LFull_6434), (6435, lg00LFull_6435), (6448, lg00LFull_6448), (6449, lg00LFull_6449),
    (6450, lg00LFull_6450), (6463, lg00LFull_6463), (6464, lg00LFull_6464), (6465, lg00LFull_6465),
    (6478, lg00LFull_6478), (6479, lg00LFull_6479), (6481, lg00LFull_6481), (6483, lg00LFull_6483),
    (6508, lg00LFull_6508), (6510, lg00LFull_6510), (6512, lg00LFull_6512), (6537, lg00LFull_6537),
    (6538, lg00LFull_6538), (6539, lg00LFull_6539), (6540, lg00LFull_6540), (6553, lg00LFull_6553),
    (6554, lg00LFull_6554), (6555, lg00LFull_6555), (6556, lg00LFull_6556), (6569, lg00LFull_6569),
    (6570, lg00LFull_6570), (6571, lg00LFull_6571), (6584, lg00LFull_6584), (6585, lg00LFull_6585),
    (6586, lg00LFull_6586), (6599, lg00LFull_6599), (6600, lg00LFull_6600), (6601, lg00LFull_6601)]

noncomputable def lg00LedgerFull_7 : List (ℕ × (CertModel LGF × LGF)) :=
  [(6614, lg00LFull_6614), (6615, lg00LFull_6615), (6617, lg00LFull_6617), (6619, lg00LFull_6619),
    (6644, lg00LFull_6644), (6646, lg00LFull_6646), (6648, lg00LFull_6648), (6673, lg00LFull_6673),
    (6674, lg00LFull_6674), (6675, lg00LFull_6675), (6676, lg00LFull_6676), (6689, lg00LFull_6689),
    (6690, lg00LFull_6690), (6691, lg00LFull_6691), (6692, lg00LFull_6692), (6705, lg00LFull_6705),
    (6706, lg00LFull_6706), (6707, lg00LFull_6707), (6720, lg00LFull_6720), (6721, lg00LFull_6721),
    (6722, lg00LFull_6722), (6735, lg00LFull_6735), (6736, lg00LFull_6736), (6737, lg00LFull_6737),
    (6750, lg00LFull_6750), (6751, lg00LFull_6751), (6753, lg00LFull_6753), (6755, lg00LFull_6755),
    (6780, lg00LFull_6780), (6782, lg00LFull_6782), (6784, lg00LFull_6784), (6809, lg00LFull_6809),
    (6810, lg00LFull_6810), (6811, lg00LFull_6811), (6812, lg00LFull_6812), (6825, lg00LFull_6825),
    (6826, lg00LFull_6826), (6827, lg00LFull_6827), (6828, lg00LFull_6828), (6841, lg00LFull_6841),
    (6842, lg00LFull_6842), (6843, lg00LFull_6843), (6856, lg00LFull_6856), (6857, lg00LFull_6857),
    (6858, lg00LFull_6858), (6871, lg00LFull_6871), (6872, lg00LFull_6872), (6873, lg00LFull_6873),
    (6886, lg00LFull_6886), (6887, lg00LFull_6887), (6889, lg00LFull_6889), (6891, lg00LFull_6891),
    (6916, lg00LFull_6916), (6918, lg00LFull_6918), (6920, lg00LFull_6920), (6945, lg00LFull_6945),
    (6946, lg00LFull_6946), (6947, lg00LFull_6947), (6948, lg00LFull_6948), (6961, lg00LFull_6961),
    (6962, lg00LFull_6962), (6963, lg00LFull_6963), (6964, lg00LFull_6964), (6977, lg00LFull_6977),
    (6978, lg00LFull_6978), (6979, lg00LFull_6979), (6992, lg00LFull_6992), (6993, lg00LFull_6993),
    (6994, lg00LFull_6994), (7007, lg00LFull_7007), (7008, lg00LFull_7008), (7009, lg00LFull_7009),
    (7022, lg00LFull_7022), (7023, lg00LFull_7023), (7025, lg00LFull_7025), (7027, lg00LFull_7027),
    (7052, lg00LFull_7052), (7054, lg00LFull_7054), (7056, lg00LFull_7056), (7081, lg00LFull_7081),
    (7082, lg00LFull_7082), (7083, lg00LFull_7083), (7084, lg00LFull_7084), (7097, lg00LFull_7097),
    (7098, lg00LFull_7098), (7099, lg00LFull_7099), (7100, lg00LFull_7100), (7113, lg00LFull_7113),
    (7114, lg00LFull_7114), (7115, lg00LFull_7115), (7128, lg00LFull_7128), (7129, lg00LFull_7129),
    (7130, lg00LFull_7130), (7143, lg00LFull_7143), (7144, lg00LFull_7144), (7145, lg00LFull_7145),
    (7158, lg00LFull_7158), (7159, lg00LFull_7159), (7160, lg00LFull_7160), (7161, lg00LFull_7161),
    (7197, lg00LFull_7197), (7198, lg00LFull_7198), (7199, lg00LFull_7199), (7200, lg00LFull_7200),
    (7229, lg00LFull_7229), (7230, lg00LFull_7230), (7231, lg00LFull_7231), (7232, lg00LFull_7232),
    (7233, lg00LFull_7233), (7234, lg00LFull_7234), (7235, lg00LFull_7235), (7236, lg00LFull_7236),
    (7237, lg00LFull_7237), (7646, lg00LFull_7646), (7647, lg00LFull_7647), (7648, lg00LFull_7648),
    (7649, lg00LFull_7649), (7650, lg00LFull_7650), (7731, lg00LFull_7731), (7732, lg00LFull_7732),
    (7733, lg00LFull_7733), (7734, lg00LFull_7734), (7735, lg00LFull_7735)]


end KAM.LG00Cert
