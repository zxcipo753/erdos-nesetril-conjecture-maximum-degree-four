module

public import ErdosNesetrilDelta4.FastCert2ChordA
public import ErdosNesetrilDelta4.FastCert2ChordB

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Fast

theorem two_chord (n : Fin 64) : fTest 2 true n = true := by
  fin_cases n
  · exact fc2ch_0
  · exact fc2ch_1
  · exact fc2ch_2
  · exact fc2ch_3
  · exact fc2ch_4
  · exact fc2ch_5
  · exact fc2ch_6
  · exact fc2ch_7
  · exact fc2ch_8
  · exact fc2ch_9
  · exact fc2ch_10
  · exact fc2ch_11
  · exact fc2ch_12
  · exact fc2ch_13
  · exact fc2ch_14
  · exact fc2ch_15
  · exact fc2ch_16
  · exact fc2ch_17
  · exact fc2ch_18
  · exact fc2ch_19
  · exact fc2ch_20
  · exact fc2ch_21
  · exact fc2ch_22
  · exact fc2ch_23
  · exact fc2ch_24
  · exact fc2ch_25
  · exact fc2ch_26
  · exact fc2ch_27
  · exact fc2ch_28
  · exact fc2ch_29
  · exact fc2ch_30
  · exact fc2ch_31
  · exact fc2ch_32
  · exact fc2ch_33
  · exact fc2ch_34
  · exact fc2ch_35
  · exact fc2ch_36
  · exact fc2ch_37
  · exact fc2ch_38
  · exact fc2ch_39
  · exact fc2ch_40
  · exact fc2ch_41
  · exact fc2ch_42
  · exact fc2ch_43
  · exact fc2ch_44
  · exact fc2ch_45
  · exact fc2ch_46
  · exact fc2ch_47
  · exact fc2ch_48
  · exact fc2ch_49
  · exact fc2ch_50
  · exact fc2ch_51
  · exact fc2ch_52
  · exact fc2ch_53
  · exact fc2ch_54
  · exact fc2ch_55
  · exact fc2ch_56
  · exact fc2ch_57
  · exact fc2ch_58
  · exact fc2ch_59
  · exact fc2ch_60
  · exact fc2ch_61
  · exact fc2ch_62
  · exact fc2ch_63

end ErdosNesetrilDelta4.Appendix.Fast
