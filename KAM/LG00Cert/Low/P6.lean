/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Format
public import KAM.LG00Cert.Low.L0
public import KAM.LG00Cert.Low.L1
public import KAM.LG00Cert.Low.L2
public import KAM.LG00Cert.Low.L3
public import KAM.LG00Cert.Low.L4
public import KAM.LG00Cert.Low.L5
public import KAM.LG00Cert.Low.L6
public import KAM.LG00Cert.Low.L7
public import KAM.LG00Cert.Low.L8
public import KAM.LG00Cert.Low.L9
public import KAM.LG00Cert.Low.L10
public import KAM.LG00Cert.Low.L11
public import KAM.LG00Cert.Low.L12
public import KAM.LG00Cert.Low.L13
public import KAM.LG00Cert.Low.L14
public import KAM.LG00Cert.Low.L15
public import KAM.LG00Cert.Low.L16
public import KAM.LG00Cert.Low.L17
public import KAM.LG00Cert.Low.L18
public import KAM.LG00Cert.Low.L19
public import KAM.LG00Cert.Low.L20
public import KAM.LG00Cert.Low.L21
public import KAM.LG00Cert.Low.L22
public import KAM.LG00Cert.Low.L23
public import KAM.LG00Cert.Low.L24
public import KAM.LG00Cert.Low.L25
public import KAM.LG00Cert.Low.L26
public import KAM.LG00Cert.Low.L27
public import KAM.LG00Cert.Low.L28
public import KAM.LG00Cert.Low.L29
public import KAM.LG00Cert.Low.L30
public import KAM.LG00Cert.Low.L31
public import KAM.LG00Cert.Low.L32
public import KAM.LG00Cert.Low.L33
public import KAM.LG00Cert.Low.L34
public import KAM.LG00Cert.Low.L35
public import KAM.LG00Cert.Low.L36
public import KAM.LG00Cert.Low.L37
public import KAM.LG00Cert.Low.L38
public import KAM.LG00Cert.Low.L39
public import KAM.LG00Cert.Low.L40
public import KAM.LG00Cert.Low.L41
public import KAM.LG00Cert.Low.L42
public import KAM.LG00Cert.Low.L43
public import KAM.LG00Cert.Low.L44
public import KAM.LG00Cert.Low.L45
public import KAM.LG00Cert.Low.L46
public import KAM.LG00Cert.Low.L47
public import KAM.LG00Cert.Low.L48
public import KAM.LG00Cert.Low.L49
public import KAM.LG00Cert.Low.L50
public import KAM.LG00Cert.Low.L51
public import KAM.LG00Cert.Low.L52
public import KAM.LG00Cert.Low.L53
public import KAM.LG00Cert.Low.L54
public import KAM.LG00Cert.Low.L55
public import KAM.LG00Cert.Low.L56
public import KAM.LG00Cert.Low.L57
public import KAM.LG00Cert.Low.L58
public import KAM.LG00Cert.Low.L59
public import KAM.LG00Cert.Low.L60
public import KAM.LG00Cert.Low.L61
public import KAM.LG00Cert.Low.L62
public import KAM.LG00Cert.Low.L63
public import KAM.LG00Cert.Low.L64
public import KAM.LG00Cert.Low.L65
public import KAM.LG00Cert.Low.L66
public import KAM.LG00Cert.Low.L67
public import KAM.LG00Cert.Low.L68
public import KAM.LG00Cert.Low.L69
public import KAM.LG00Cert.Low.L70
public import KAM.LG00Cert.Low.L71
public import KAM.LG00Cert.Low.L72
public import KAM.LG00Cert.Low.L73
public import KAM.LG00Cert.Low.L74
public import KAM.LG00Cert.Low.L75
public import KAM.LG00Cert.Low.L76
public import KAM.LG00Cert.Low.L77
public import KAM.LG00Cert.Low.L78
public import KAM.LG00Cert.Low.L79
public import KAM.LG00Cert.Low.L80
public import KAM.LG00Cert.Low.L81
public import KAM.LG00Cert.Low.L82
public import KAM.LG00Cert.Low.L83
public import KAM.LG00Cert.Low.L84
public import KAM.LG00Cert.Low.L85
public import KAM.LG00Cert.Low.L86
public import KAM.LG00Cert.Low.L87
public import KAM.LG00Cert.Low.L88
public import KAM.LG00Cert.Low.L89
public import KAM.LG00Cert.Low.L90
public import KAM.LG00Cert.Low.L91
public import KAM.LG00Cert.Low.L92
public import KAM.LG00Cert.Low.L93
public import KAM.LG00Cert.Low.L94
public import KAM.LG00Cert.Low.L95
public import KAM.LG00Cert.Low.L96
public import KAM.LG00Cert.Low.L97
public import KAM.LG00Cert.Low.L98
public import KAM.LG00Cert.Low.L99
public import KAM.LG00Cert.Low.L100
public import KAM.LG00Cert.Low.L101
public import KAM.LG00Cert.Low.L102
public import KAM.LG00Cert.Low.L103
public import KAM.LG00Cert.Low.L104
public import KAM.LG00Cert.Low.L105
public import KAM.LG00Cert.Low.L106
public import KAM.LG00Cert.Low.L107
public import KAM.LG00Cert.Low.L108
public import KAM.LG00Cert.Low.L109
public import KAM.LG00Cert.Low.L110
public import KAM.LG00Cert.Low.L111
public import KAM.LG00Cert.Low.L112
public import KAM.LG00Cert.Low.L113
public import KAM.LG00Cert.Low.P5

/-!
# LG00 cfgLow ledger pairs, part 6 (generated)
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

noncomputable def lg00LLow_6845 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6845m_0⟩, ⟨1839725867998301219026⟩⟩, ⟨335145307389558745810989713290⟩)

noncomputable def lg00LLow_6846 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6846m_0⟩, ⟨1839725867998301219026⟩⟩, ⟨335145307389558745810989713290⟩)

noncomputable def lg00LLow_6847 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6847m_0⟩, ⟨613241955999433741906⟩⟩, ⟨111715102463186248603663237824⟩)

noncomputable def lg00LLow_6856 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6856m_0⟩, ⟨14355765054201554⟩⟩, ⟨2615208806699586518867772⟩)

noncomputable def lg00LLow_6857 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6857m_0⟩, ⟨43067295162601879⟩⟩, ⟨7845248802929181893455264⟩)

noncomputable def lg00LLow_6858 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6858m_0⟩, ⟨14355765054201554⟩⟩, ⟨2615082934309727297818506⟩)

noncomputable def lg00LLow_6859 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6859m_0⟩, ⟨129201885487802851⟩⟩, ⟨23536879260296278669808964⟩)

noncomputable def lg00LLow_6860 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6860m_0⟩, ⟨43067295162601879⟩⟩, ⟨7845626420098759556603067⟩)

noncomputable def lg00LLow_6861 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6861m_0⟩, ⟨43067295162601879⟩⟩, ⟨7845626420098759556603067⟩)

noncomputable def lg00LLow_6871 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6871m_0⟩, ⟨138377094629629799701⟩⟩, ⟨2008027610653535618021427048⟩)

noncomputable def lg00LLow_6872 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6872m_0⟩, ⟨257591241159943413674⟩⟩, ⟨2283741876417968123971448280⟩)

noncomputable def lg00LLow_6873 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6873m_0⟩, ⟨138377094629629799715⟩⟩, ⟨1946322270219835540348210664⟩)

noncomputable def lg00LLow_6874 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6874m_0⟩, ⟨615233680750884255551⟩⟩, ⟨3308599948821305491599975302⟩)

noncomputable def lg00LLow_6875 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6875m_0⟩, ⟨257591241159943413674⟩⟩, ⟨2320982492954762314524720290⟩)

noncomputable def lg00LLow_6876 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6876m_0⟩, ⟨257591241159943413674⟩⟩, ⟨2320982492954762314524720290⟩)

noncomputable def lg00LLow_6877 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6877m_0⟩, ⟨138377094629629799715⟩⟩, ⟨2008027610653535618021427090⟩)

noncomputable def lg00LLow_6886 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6886m_0⟩, ⟨1⟩⟩, ⟨382977206133921854129884⟩)

noncomputable def lg00LLow_6887 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6887m_0⟩, ⟨97942818243079487505⟩⟩, ⟨106549709738760310886527351401⟩)

noncomputable def lg00LLow_6889 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6889m_0⟩, ⟨1252893117125163783105951⟩⟩, ⟨532747296290398520484251089434⟩)

noncomputable def lg00LLow_6891 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6891m_0⟩, ⟨250578623425032756622206⟩⟩, ⟨106549459258079704096850217944⟩)

noncomputable def lg00LLow_6893 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6893m_0⟩, ⟨6264465585625818915524662⟩⟩, ⟨2663736481451992602421255446870⟩)

noncomputable def lg00LLow_6895 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6895m_0⟩, ⟨1252893117125163783105951⟩⟩, ⟨532747296290398520484251089434⟩)

noncomputable def lg00LLow_6897 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6897m_0⟩, ⟨1252893117125163783105951⟩⟩, ⟨532747296290398520484251089434⟩)

noncomputable def lg00LLow_6899 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6899m_0⟩, ⟨250578623425032756622206⟩⟩, ⟨106549459258079704096850217944⟩)

noncomputable def lg00LLow_6916 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6916m_0⟩, ⟨97942818243079487505⟩⟩, ⟨106549709738760310886527351401⟩)

noncomputable def lg00LLow_6918 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6918m_0⟩, ⟨1252893117125163783105951⟩⟩, ⟨532747296290398520484251089434⟩)

noncomputable def lg00LLow_6920 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6920m_0⟩, ⟨250578623425032756622206⟩⟩, ⟨106549459258079704096850217944⟩)

noncomputable def lg00LLow_6922 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6922m_0⟩, ⟨6264465585625818915524662⟩⟩, ⟨2663736481451992602421255446870⟩)

noncomputable def lg00LLow_6924 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6924m_0⟩, ⟨1252893117125163783105951⟩⟩, ⟨532747296290398520484251089434⟩)

noncomputable def lg00LLow_6926 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6926m_0⟩, ⟨1252893117125163783105951⟩⟩, ⟨532747296290398520484251089434⟩)

noncomputable def lg00LLow_6928 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6928m_0⟩, ⟨250578623425032756622206⟩⟩, ⟨106549459258079704096850217944⟩)

noncomputable def lg00LLow_6945 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6945m_0⟩, ⟨0⟩⟩, ⟨39614081257132168796771975168⟩)

noncomputable def lg00LLow_6946 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6946m_0⟩, ⟨125289311712516378311741⟩⟩, ⟨53274729629039852048425108998⟩)

noncomputable def lg00LLow_6947 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6947m_0⟩, ⟨626446558562581891553815⟩⟩, ⟨266373648145199260242125544745⟩)

noncomputable def lg00LLow_6948 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6948m_0⟩, ⟨125289311712516378311942⟩⟩, ⟨53274729629039852048425109009⟩)

noncomputable def lg00LLow_6949 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6949m_0⟩, ⟨3132232792812909457763170⟩⟩, ⟨1331868240725996301210627723476⟩)

noncomputable def lg00LLow_6950 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6950m_0⟩, ⟨626446558562581891553815⟩⟩, ⟨266373648145199260242125544745⟩)

noncomputable def lg00LLow_6951 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6951m_0⟩, ⟨626446558562581891553815⟩⟩, ⟨266373648145199260242125544745⟩)

noncomputable def lg00LLow_6952 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6952m_0⟩, ⟨125289311712516378311942⟩⟩, ⟨53274729629039852048425109009⟩)

noncomputable def lg00LLow_6961 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6961m_0⟩, ⟨0⟩⟩, ⟨39614081257132168796771975168⟩)

noncomputable def lg00LLow_6962 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6962m_0⟩, ⟨125289311712516378311741⟩⟩, ⟨53274729629039852048425108998⟩)

noncomputable def lg00LLow_6963 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6963m_0⟩, ⟨626446558562581891553815⟩⟩, ⟨266373648145199260242125544757⟩)

noncomputable def lg00LLow_6964 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6964m_0⟩, ⟨125289311712516378311942⟩⟩, ⟨53274729629039852048425108998⟩)

noncomputable def lg00LLow_6978 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6978m_0⟩, ⟨1252893117125163783107630⟩⟩, ⟨532747044452015122920315955510⟩)

noncomputable def lg00LLow_6979 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6979m_0⟩, ⟨250578623425032756623884⟩⟩, ⟨106549408890403024584063191182⟩)

noncomputable def lg00LLow_6980 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6980m_0⟩, ⟨6264465585625818915526340⟩⟩, ⟨2663736366223203202205586199378⟩)

noncomputable def lg00LLow_6981 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6981m_0⟩, ⟨1252893117125163783107630⟩⟩, ⟨532747273244640640441117239940⟩)

noncomputable def lg00LLow_6982 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6982m_0⟩, ⟨1252893117125163783107630⟩⟩, ⟨532747273244640640441117239940⟩)

noncomputable def lg00LLow_6983 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6983m_0⟩, ⟨250578623425032756623884⟩⟩, ⟨106549454648928128088223448080⟩)

noncomputable def lg00LLow_6992 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_6992m_0⟩, ⟨1211259961998051275⟩⟩, ⟨515044286798810212601253⟩)

noncomputable def lg00LLow_6993 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6993m_0⟩, ⟨6056299809990251196⟩⟩, ⟨2575220328044377057009553⟩)

noncomputable def lg00LLow_6994 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_6994m_0⟩, ⟨1211259961998051275⟩⟩, ⟨515044065608875411401994⟩)

noncomputable def lg00LLow_6995 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6995m_0⟩, ⟨30281499049951250807⟩⟩, ⟨12876107169970255315029711⟩)

noncomputable def lg00LLow_6996 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6996m_0⟩, ⟨6056299809990251196⟩⟩, ⟨2575221433994051063005986⟩)

noncomputable def lg00LLow_6997 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6997m_0⟩, ⟨6056299809990251196⟩⟩, ⟨2575221433994051063005986⟩)

noncomputable def lg00LLow_6998 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_6998m_0⟩, ⟨1211259961998051275⟩⟩, ⟨515044286798810212601332⟩)

noncomputable def lg00LLow_7007 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7007m_0⟩, ⟨139588354591627850976⟩⟩, ⟨2008522826768167171233094545⟩)

noncomputable def lg00LLow_7008 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7008m_0⟩, ⟨263647540969933664870⟩⟩, ⟨2286219535391942011511761121⟩)

noncomputable def lg00LLow_7009 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7009m_0⟩, ⟨139588354591627850990⟩⟩, ⟨1946821767217465154698900356⟩)

noncomputable def lg00LLow_7010 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7010m_0⟩, ⟨645515179800835506358⟩⟩, ⟨3320992394295804170836479303⟩)

noncomputable def lg00LLow_7011 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7011m_0⟩, ⟨263647540969933664870⟩⟩, ⟨2323481125087239206376205096⟩)

noncomputable def lg00LLow_7012 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7012m_0⟩, ⟨263647540969933664870⟩⟩, ⟨2323481125087239206376205096⟩)

noncomputable def lg00LLow_7013 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7013m_0⟩, ⟨139588354591627850990⟩⟩, ⟨2008522826768167171233094582⟩)

noncomputable def lg00LLow_7022 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7022m_0⟩, ⟨1⟩⟩, ⟨133172556930397057100⟩)

noncomputable def lg00LLow_7023 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7023m_0⟩, ⟨187448751562660540097⟩⟩, ⟨126021157248022600158314420574⟩)

noncomputable def lg00LLow_7025 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7025m_0⟩, ⟨49170878481624857409507⟩⟩, ⟨630105738006478276980017394908⟩)

noncomputable def lg00LLow_7027 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7027m_0⟩, ⟨9834175696324971483150⟩⟩, ⟨126021147601295655396003479041⟩)

noncomputable def lg00LLow_7029 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7029m_0⟩, ⟨245854392408124287041262⟩⟩, ⟨3150528690032391384900086974235⟩)

noncomputable def lg00LLow_7031 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7031m_0⟩, ⟨49170878481624857409507⟩⟩, ⟨630105738006478276980017394908⟩)

noncomputable def lg00LLow_7033 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7033m_0⟩, ⟨49170878481624857409507⟩⟩, ⟨630105738006478276980017394908⟩)

noncomputable def lg00LLow_7035 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7035m_0⟩, ⟨9834175696324971483150⟩⟩, ⟨126021147601295655396003479041⟩)

noncomputable def lg00LLow_7052 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7052m_0⟩, ⟨187448751562660540097⟩⟩, ⟨126021157248022600158314420574⟩)

noncomputable def lg00LLow_7054 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7054m_0⟩, ⟨49170878481624857409507⟩⟩, ⟨630105738006478276980017394908⟩)

noncomputable def lg00LLow_7056 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7056m_0⟩, ⟨9834175696324971483150⟩⟩, ⟨126021147601295655396003479041⟩)

noncomputable def lg00LLow_7058 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7058m_0⟩, ⟨245854392408124287041262⟩⟩, ⟨3150528690032391384900086974235⟩)

noncomputable def lg00LLow_7060 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7060m_0⟩, ⟨49170878481624857409507⟩⟩, ⟨630105738006478276980017394908⟩)

noncomputable def lg00LLow_7062 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7062m_0⟩, ⟨49170878481624857409507⟩⟩, ⟨630105738006478276980017394908⟩)

noncomputable def lg00LLow_7063 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7063m_0⟩, ⟨0⟩⟩, ⟨79228162514264337593543950336⟩)

noncomputable def lg00LLow_7064 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7064m_0⟩, ⟨9834175696324971483150⟩⟩, ⟨126021147601295655396003479041⟩)

noncomputable def lg00LLow_7082 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7082m_0⟩, ⟨4917087848162485742370⟩⟩, ⟨63010573800647827698001739559⟩)

noncomputable def lg00LLow_7083 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7083m_0⟩, ⟨24585439240812428705659⟩⟩, ⟨315052869003239138490008697495⟩)

noncomputable def lg00LLow_7084 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7084m_0⟩, ⟨4917087848162485742480⟩⟩, ⟨63010573800647827698001739559⟩)

noncomputable def lg00LLow_7085 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7085m_0⟩, ⟨122927196204062143521536⟩⟩, ⟨1575264345016195692450043487149⟩)

noncomputable def lg00LLow_7086 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7086m_0⟩, ⟨24585439240812428705659⟩⟩, ⟨315052869003239138490008697484⟩)

noncomputable def lg00LLow_7087 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7087m_0⟩, ⟨24585439240812428705659⟩⟩, ⟨315052869003239138490008697484⟩)

noncomputable def lg00LLow_7088 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7088m_0⟩, ⟨4917087848162485742480⟩⟩, ⟨63010573800647827698001739552⟩)

noncomputable def lg00LLow_7099 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7099m_0⟩, ⟨24585439240812428705659⟩⟩, ⟨315052869003239138490008697484⟩)

noncomputable def lg00LLow_7100 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7100m_0⟩, ⟨4917087848162485742480⟩⟩, ⟨63010573800647827698001739552⟩)

noncomputable def lg00LLow_7101 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7101m_0⟩, ⟨122927196204062143521536⟩⟩, ⟨1575264345016195692450043487149⟩)

noncomputable def lg00LLow_7102 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7102m_0⟩, ⟨24585439240812428705659⟩⟩, ⟨315052869003239138490008697484⟩)

noncomputable def lg00LLow_7103 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7103m_0⟩, ⟨24585439240812428705659⟩⟩, ⟨315052869003239138490008697484⟩)

noncomputable def lg00LLow_7104 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7104m_0⟩, ⟨4917087848162485742480⟩⟩, ⟨63010573800647827698001739552⟩)

noncomputable def lg00LLow_7113 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7113m_0⟩, ⟨9834175696324971484740⟩⟩, ⟨126021146386127327243248189578⟩)

noncomputable def lg00LLow_7117 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7117m_0⟩, ⟨49170878481624857411318⟩⟩, ⟨630105731930636636216240947474⟩)

noncomputable def lg00LLow_7118 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7118m_0⟩, ⟨49170878481624857411318⟩⟩, ⟨630105731930636636216240947474⟩)

noncomputable def lg00LLow_7119 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7119m_0⟩, ⟨9834175696324971484960⟩⟩, ⟨126021146386127327243248189588⟩)

noncomputable def lg00LLow_7128 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7128m_0⟩, ⟨16530010053661⟩⟩, ⟨211825666012623857559⟩)

noncomputable def lg00LLow_7129 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7129m_0⟩, ⟨82650050262681⟩⟩, ⟨1059128095423758718113⟩)

noncomputable def lg00LLow_7130 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7130m_0⟩, ⟨16530010053661⟩⟩, ⟨211825619084751743713⟩)

noncomputable def lg00LLow_7131 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7131m_0⟩, ⟨413250251307783⟩⟩, ⟨5295641650315596436377⟩)

noncomputable def lg00LLow_7133 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7133m_0⟩, ⟨82650050262681⟩⟩, ⟨1059128330063119287363⟩)

noncomputable def lg00LLow_7134 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7134m_0⟩, ⟨16530010053661⟩⟩, ⟨211825666012623857576⟩)

noncomputable def lg00LLow_7143 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7143m_0⟩, ⟨139588371121637904637⟩⟩, ⟨2008522976687300013898310370⟩)

noncomputable def lg00LLow_7144 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7144m_0⟩, ⟨263647623619983927551⟩⟩, ⟨2286220259890799251429583798⟩)

noncomputable def lg00LLow_7145 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7145m_0⟩, ⟨139588371121637904651⟩⟩, ⟨1946821933627191158309057066⟩)

noncomputable def lg00LLow_7146 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7146m_0⟩, ⟨645515593051086814141⟩⟩, ⟨3320996015905096591765188042⟩)

noncomputable def lg00LLow_7147 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7147m_0⟩, ⟨263647623619983927551⟩⟩, ⟨2323481957010591032293121061⟩)

noncomputable def lg00LLow_7148 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7148m_0⟩, ⟨263647623619983927551⟩⟩, ⟨2323481957010591032293121061⟩)

noncomputable def lg00LLow_7149 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7149m_0⟩, ⟨139588371121637904651⟩⟩, ⟨2008522976687300013898310422⟩)

noncomputable def lg00LLow_7158 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7158m_0⟩, ⟨60109747323414464⟩⟩, ⟨3327821162176843416044⟩)

noncomputable def lg00LLow_7159 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7159m_0⟩, ⟨65912057703435940⟩⟩, ⟨3844127224340557987926⟩)

noncomputable def lg00LLow_7160 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7160m_0⟩, ⟨60061530857734340⟩⟩, ⟨3239247217808364088700⟩)

noncomputable def lg00LLow_7161 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7161m_0⟩, ⟨64147423508825339⟩⟩, ⟨30995557583510962159642⟩)

noncomputable def lg00LLow_7162 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7162m_0⟩, ⟨59348662241818476⟩⟩, ⟨5584581649277577450522⟩)

noncomputable def lg00LLow_7163 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7163m_0⟩, ⟨65941175968723762⟩⟩, ⟨3804663401356356887082⟩)

noncomputable def lg00LLow_7164 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7164m_0⟩, ⟨70575356680244393⟩⟩, ⟨35555720890747759199986⟩)

noncomputable def lg00LLow_7165 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7165m_0⟩, ⟨65941175968723762⟩⟩, ⟨3804663401356356887082⟩)

noncomputable def lg00LLow_7166 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7166m_0⟩, ⟨60109747323414464⟩⟩, ⟨3327821162176843416044⟩)

noncomputable def lg00LLow_7167 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7167m_0⟩, ⟨64147359476334962⟩⟩, ⟨30105319723255691184482⟩)

noncomputable def lg00LLow_7168 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7168m_0⟩, ⟨70575356680244393⟩⟩, ⟨35555720890747759199986⟩)

noncomputable def lg00LLow_7169 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7169m_0⟩, ⟨64147359476334962⟩⟩, ⟨30105319723255691184482⟩)

noncomputable def lg00LLow_7170 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7170m_0⟩, ⟨10050362720759336⟩⟩, ⟨144613654321485601000777⟩)

noncomputable def lg00LLow_7197 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7197m_0⟩, ⟨1234166928178193821⟩⟩, ⟨351907689752075829677792⟩)

noncomputable def lg00LLow_7198 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7198m_0⟩, ⟨1386590962154086208⟩⟩, ⟨338325490146607789035416⟩)

noncomputable def lg00LLow_7199 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7199m_0⟩, ⟨2813272597138537009⟩⟩, ⟨329749722390934067165447⟩)

noncomputable def lg00LLow_7200 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7200m_0⟩, ⟨1394706022176434505⟩⟩, ⟨346228915614257689156762⟩)

noncomputable def lg00LLow_7201 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7201m_0⟩, ⟨1847471062348825791⟩⟩, ⟨362288648341118487417182⟩)

noncomputable def lg00LLow_7202 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7202m_0⟩, ⟨3268068411000510865⟩⟩, ⟨351462862980232245300967⟩)

noncomputable def lg00LLow_7203 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7203m_0⟩, ⟨2140448560464356467⟩⟩, ⟨344465776212515595221903⟩)

noncomputable def lg00LLow_7204 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7204m_0⟩, ⟨3268068411000510865⟩⟩, ⟨351462862980232245300967⟩)

noncomputable def lg00LLow_7205 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7205m_0⟩, ⟨8010117413617777833⟩⟩, ⟨388654170032803966447828⟩)

noncomputable def lg00LLow_7206 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7206m_0⟩, ⟨3858702393483950402⟩⟩, ⟨468720309617078584930712⟩)

noncomputable def lg00LLow_7207 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7207m_0⟩, ⟨2140448560464356467⟩⟩, ⟨344465776212515595221903⟩)

noncomputable def lg00LLow_7208 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7208m_0⟩, ⟨3858702393483950402⟩⟩, ⟨468720309617078584930712⟩)

noncomputable def lg00LLow_7230 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7230m_0⟩, ⟨80290626570844323⟩⟩, ⟨314589812432765473020⟩)

noncomputable def lg00LLow_7231 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7231m_0⟩, ⟨80041544046053985⟩⟩, ⟨301275588898775295764⟩)

noncomputable def lg00LLow_7232 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7232m_0⟩, ⟨71502407627979485⟩⟩, ⟨786481750236225927096⟩)

noncomputable def lg00LLow_7233 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7233m_0⟩, ⟨67865730760060165⟩⟩, ⟨318444429598153678388⟩)

noncomputable def lg00LLow_7234 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7234m_0⟩, ⟨139368138388039650⟩⟩, ⟨1097165662280746985666⟩)

noncomputable def lg00LLow_7235 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7235m_0⟩, ⟨53077238659370207⟩⟩, ⟨1467613373058739659000⟩)

noncomputable def lg00LLow_7236 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7236m_0⟩, ⟨78268933052227300⟩⟩, ⟨3116216449210828281094⟩)

noncomputable def lg00LLow_7237 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7237m_0⟩, ⟨131346171711597507⟩⟩, ⟨4582607525180043068494⟩)

noncomputable def lg00LLow_7238 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7238m_0⟩, ⟨55726224895223578⟩⟩, ⟨338902449398479642726⟩)

noncomputable def lg00LLow_7239 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7239m_0⟩, ⟨49925443538681548⟩⟩, ⟨322468951892200528934⟩)

noncomputable def lg00LLow_7240 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7240m_0⟩, ⟨59608792142037403⟩⟩, ⟨747741375857500584924⟩)

noncomputable def lg00LLow_7241 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7241m_0⟩, ⟨55179643549717596⟩⟩, ⟨314132362445844678228⟩)

noncomputable def lg00LLow_7242 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7242m_0⟩, ⟨114788435691754999⟩⟩, ⟨1058212826376752631366⟩)

noncomputable def lg00LLow_7243 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7243m_0⟩, ⟨57594751478780041⟩⟩, ⟨1432313939481656512520⟩)

noncomputable def lg00LLow_7244 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7244m_0⟩, ⟨79529368238533291⟩⟩, ⟨2977191439056585506258⟩)

noncomputable def lg00LLow_7245 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7245m_0⟩, ⟨137124119717313332⟩⟩, ⟨4406215578879430155350⟩)

noncomputable def lg00LLow_7246 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7246m_0⟩, ⟨49925443538681548⟩⟩, ⟨322468951892200528934⟩)

noncomputable def lg00LLow_7247 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7247m_0⟩, ⟨58530493071985699⟩⟩, ⟨360629579777053317094⟩)

noncomputable def lg00LLow_7248 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7248m_0⟩, ⟨66699978904372883⟩⟩, ⟨714643375107117059724⟩)

noncomputable def lg00LLow_7249 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7249m_0⟩, ⟨74154246174195823⟩⟩, ⟨428127363257232633644⟩)

noncomputable def lg00LLow_7250 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7250m_0⟩, ⟨140854225078568706⟩⟩, ⟨1141029916722231526672⟩)

noncomputable def lg00LLow_7251 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7251m_0⟩, ⟨69490450411747074⟩⟩, ⟨1414073719713669728334⟩)

noncomputable def lg00LLow_7252 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7252m_0⟩, ⟨83517333919930007⟩⟩, ⟨3110176959333650344290⟩)

noncomputable def lg00LLow_7253 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7253m_0⟩, ⟨153007784331677081⟩⟩, ⟨4507630223033015064042⟩)

noncomputable def lg00LLow_7254 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7254m_0⟩, ⟨59608792142037403⟩⟩, ⟨747741375857500584924⟩)

noncomputable def lg00LLow_7255 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7255m_0⟩, ⟨55179643549717596⟩⟩, ⟨314132362445844678228⟩)

noncomputable def lg00LLow_7256 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7256m_0⟩, ⟨114788435691754999⟩⟩, ⟨1058212826376752631366⟩)

noncomputable def lg00LLow_7257 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7257m_0⟩, ⟨66699978904372883⟩⟩, ⟨714643375107117059724⟩)

noncomputable def lg00LLow_7258 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7258m_0⟩, ⟨74154246174195823⟩⟩, ⟨428127363257232633644⟩)

noncomputable def lg00LLow_7259 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7259m_0⟩, ⟨140854225078568706⟩⟩, ⟨1141029916722231526672⟩)

noncomputable def lg00LLow_7260 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7260m_0⟩, ⟨56279832431005260⟩⟩, ⟨1880596922147459675766⟩)

noncomputable def lg00LLow_7261 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7261m_0⟩, ⟨59508424359753389⟩⟩, ⟨749551300253382153560⟩)

noncomputable def lg00LLow_7262 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7262m_0⟩, ⟨115788256790758649⟩⟩, ⟨1449169577631883567620⟩)

noncomputable def lg00LLow_7263 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7263m_0⟩, ⟨59508424359753389⟩⟩, ⟨749551300253382153560⟩)

noncomputable def lg00LLow_7264 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7264m_0⟩, ⟨57657460208873775⟩⟩, ⟨133195803437924392132⟩)

noncomputable def lg00LLow_7266 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7266m_0⟩, ⟨232954141359385813⟩⟩, ⟨2004266953109560060586⟩)

noncomputable def lg00LLow_7267 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7267m_0⟩, ⟨75200800238413493⟩⟩, ⟨3432408396645540893712⟩)

noncomputable def lg00LLow_7268 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7268m_0⟩, ⟨65269061346801395⟩⟩, ⟨1439729045232146476224⟩)

noncomputable def lg00LLow_7269 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7269m_0⟩, ⟨140469861585214888⟩⟩, ⟨4863366618564401315006⟩)

noncomputable def lg00LLow_7270 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7270m_0⟩, ⟨73357116922281470⟩⟩, ⟨7279592410442257725630⟩)

noncomputable def lg00LLow_7271 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7271m_0⟩, ⟨62898133925345843⟩⟩, ⟨1772856340204805157138⟩)

noncomputable def lg00LLow_7273 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7273m_0⟩, ⟨276725112432842201⟩⟩, ⟨12572225341731575152266⟩)

noncomputable def lg00LLow_7274 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7274m_0⟩, ⟨57594751478780041⟩⟩, ⟨1432313939481656512520⟩)

noncomputable def lg00LLow_7275 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7275m_0⟩, ⟨79529368238533291⟩⟩, ⟨2977191439056585506258⟩)

noncomputable def lg00LLow_7276 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7276m_0⟩, ⟨137124119717313332⟩⟩, ⟨4406215578879430155350⟩)

noncomputable def lg00LLow_7277 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7277m_0⟩, ⟨69490450411747074⟩⟩, ⟨1414073719713669728334⟩)

noncomputable def lg00LLow_7278 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7278m_0⟩, ⟨83517333919930007⟩⟩, ⟨3110176959333650344290⟩)

noncomputable def lg00LLow_7279 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7279m_0⟩, ⟨153007784331677081⟩⟩, ⟨4507630223033015064042⟩)

noncomputable def lg00LLow_7280 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7280m_0⟩, ⟨75200800238413493⟩⟩, ⟨3432408396645540893712⟩)

noncomputable def lg00LLow_7281 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7281m_0⟩, ⟨73357116922281470⟩⟩, ⟨7279592410442257725630⟩)

noncomputable def lg00LLow_7282 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7282m_0⟩, ⟨148557917160694963⟩⟩, ⟨10710588463244280615708⟩)

noncomputable def lg00LLow_7283 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7283m_0⟩, ⟨65269061346801395⟩⟩, ⟨1439729045232146476224⟩)

noncomputable def lg00LLow_7284 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7284m_0⟩, ⟨62898133925345843⟩⟩, ⟨1772856340204805157138⟩)

noncomputable def lg00LLow_7286 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7286m_0⟩, ⟨276725112432842201⟩⟩, ⟨12572225341731575152266⟩)

noncomputable def lg00LLow_7287 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7287m_0⟩, ⟨106873323528773592⟩⟩, ⟨6693513406801725731208⟩)

noncomputable def lg00LLow_7288 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7288m_0⟩, ⟨87722968895889273⟩⟩, ⟨14252683888087069102790⟩)

noncomputable def lg00LLow_7289 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7289m_0⟩, ⟨194596292424662865⟩⟩, ⟨9539951398782764478934⟩)

noncomputable def lg00LLow_7290 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7290m_0⟩, ⟨87722968895889273⟩⟩, ⟨14252683888087069102790⟩)

noncomputable def lg00LLow_7291 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7291m_0⟩, ⟨89507872008780229⟩⟩, ⟨15392118851316476432472⟩)

noncomputable def lg00LLow_7293 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7293m_0⟩, ⟨371827133329332367⟩⟩, ⟨36816007787386674180848⟩)

noncomputable def lg00LLow_7647 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7647m_0⟩, ⟨488464140671388996⟩⟩, ⟨436071924211802380530⟩)

noncomputable def lg00LLow_7648 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7648m_0⟩, ⟨830279140972304918⟩⟩, ⟨680305686795009912608⟩)

noncomputable def lg00LLow_7649 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7649m_0⟩, ⟨488620099781250585⟩⟩, ⟨36642060258643821634229⟩)

noncomputable def lg00LLow_7650 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7650m_0⟩, ⟨889459920082293464⟩⟩, ⟨67993578414853384321433⟩)

noncomputable def lg00LLow_7651 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7651m_0⟩, ⟨516999516471307576⟩⟩, ⟨585948962756703067742⟩)

noncomputable def lg00LLow_7652 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7652m_0⟩, ⟨335254653347548681⟩⟩, ⟨418150823972059579224⟩)

noncomputable def lg00LLow_7653 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7653m_0⟩, ⟨461691564041755366⟩⟩, ⟨1896217156685105255372⟩)

noncomputable def lg00LLow_7654 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7654m_0⟩, ⟨391673261058508910⟩⟩, ⟨5393198091533508399568⟩)

noncomputable def lg00LLow_7655 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7655m_0⟩, ⟨335254653347548681⟩⟩, ⟨418150823972059579224⟩)

noncomputable def lg00LLow_7656 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7656m_0⟩, ⟨1219070185456575928⟩⟩, ⟨1148188965611660811430⟩)

noncomputable def lg00LLow_7657 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7657m_0⟩, ⟨356748576825154498⟩⟩, ⟨2756189698856857808110⟩)

noncomputable def lg00LLow_7658 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7658m_0⟩, ⟨879021437970396206⟩⟩, ⟨10032938578881235209836⟩)

noncomputable def lg00LLow_7659 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7659m_0⟩, ⟨461691564041755366⟩⟩, ⟨1896217156685105255372⟩)

noncomputable def lg00LLow_7660 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7660m_0⟩, ⟨356748576825154498⟩⟩, ⟨2756189698856857808110⟩)

noncomputable def lg00LLow_7661 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7661m_0⟩, ⟨344209075620645357⟩⟩, ⟨7791785883858240279340⟩)

noncomputable def lg00LLow_7662 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7662m_0⟩, ⟨402175513699332830⟩⟩, ⟨34958697043548337104630⟩)

noncomputable def lg00LLow_7663 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7663m_0⟩, ⟨391673261058508910⟩⟩, ⟨5393198091533508399568⟩)

noncomputable def lg00LLow_7664 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7664m_0⟩, ⟨879021437970396206⟩⟩, ⟨10032938578881235209836⟩)

noncomputable def lg00LLow_7665 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7665m_0⟩, ⟨402175513699332830⟩⟩, ⟨34958697043548337104630⟩)

noncomputable def lg00LLow_7666 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7666m_0⟩, ⟨534547778832894936⟩⟩, ⟨130109579113421652475903⟩)

noncomputable def lg00LLow_7732 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7732m_0⟩, ⟨26051420835807413120000377⟩⟩, ⟨23257169291296126959442739549⟩)

noncomputable def lg00LLow_7733 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7733m_0⟩, ⟨44281554185189595626667061⟩⟩, ⟨36282969962400528670400954556⟩)

noncomputable def lg00LLow_7734 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7734m_0⟩, ⟨26059738655000031200001141⟩⟩, ⟨1954243213794337153822174310885⟩)

noncomputable def lg00LLow_7735 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7735m_0⟩, ⟨47437862404388984746667811⟩⟩, ⟨3626324182125513830473156663046⟩)

noncomputable def lg00LLow_7736 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7736m_0⟩, ⟨27573307545136404053333790⟩⟩, ⟨31250611347024163610412081208⟩)

noncomputable def lg00LLow_7737 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7737m_0⟩, ⟨17880248178535929653333816⟩⟩, ⟨22301377278509844222736972906⟩)

noncomputable def lg00LLow_7738 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7738m_0⟩, ⟨24623550082226952853334474⟩⟩, ⟨101131581689872280282780419831⟩)

noncomputable def lg00LLow_7739 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7739m_0⟩, ⟨20889240589787141866667277⟩⟩, ⟨287637231548453781307503287757⟩)

noncomputable def lg00LLow_7740 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7740m_0⟩, ⟨17880248178535929653333816⟩⟩, ⟨22301377278509844222736972906⟩)

noncomputable def lg00LLow_7741 : CertModel LGF × LGF :=
  (⟨2, ⟨lg00LLow_7741m_0⟩, ⟨65017076557684049493333884⟩⟩, ⟨61236744832621909940139882899⟩)

noncomputable def lg00LLow_7742 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7742m_0⟩, ⟨19026590764008239893333916⟩⟩, ⟨146996783939032416429941547430⟩)

noncomputable def lg00LLow_7743 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7743m_0⟩, ⟨46881143358421130986667811⟩⟩, ⟨535090057540332544520515816923⟩)

noncomputable def lg00LLow_7744 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7744m_0⟩, ⟨24623550082226952853334474⟩⟩, ⟨101131581689872280282780419831⟩)

noncomputable def lg00LLow_7745 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7745m_0⟩, ⟨19026590764008239893333916⟩⟩, ⟨146996783939032416429941547430⟩)

noncomputable def lg00LLow_7746 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7746m_0⟩, ⟨18357817366434419040001351⟩⟩, ⟨415561913805772814892703905833⟩)

noncomputable def lg00LLow_7747 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7747m_0⟩, ⟨21449360730631084266668031⟩⟩, ⟨1864463842322577978907941553065⟩)

noncomputable def lg00LLow_7748 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7748m_0⟩, ⟨20889240589787141866667277⟩⟩, ⟨287637231548453781307503287757⟩)

noncomputable def lg00LLow_7749 : CertModel LGF × LGF :=
  (⟨1, ⟨lg00LLow_7749m_0⟩, ⟨46881143358421130986667811⟩⟩, ⟨535090057540332544520515816923⟩)

noncomputable def lg00LLow_7750 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7750m_0⟩, ⟨21449360730631084266668031⟩⟩, ⟨1864463842322577978907941553065⟩)

noncomputable def lg00LLow_7751 : CertModel LGF × LGF :=
  (⟨0, ⟨lg00LLow_7751m_0⟩, ⟨28509214871087729920001253⟩⟩, ⟨6939177552715821465376005409988⟩)


end KAM.LG00Cert
