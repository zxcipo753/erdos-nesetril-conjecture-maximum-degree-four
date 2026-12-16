module

public import ErdosNesetrilDelta4.FastCert2ClearB1
public import ErdosNesetrilDelta4.FastCert2ClearB2
public import ErdosNesetrilDelta4.FastCert2ClearB3
public import ErdosNesetrilDelta4.FastCert2ClearB4

@[expose] public section

namespace ErdosNesetrilDelta4.Appendix.Fast

theorem two_clear_hi (n : Fin 32) : fTest 2 false ⟨n.val + 32, by omega⟩ = true := by
  fin_cases n
  · exact fc2cl_32
  · exact fc2cl_33
  · exact fc2cl_34
  · exact fc2cl_35
  · exact fc2cl_36
  · exact fc2cl_37
  · exact fc2cl_38
  · exact fc2cl_39
  · exact fc2cl_40
  · exact fc2cl_41
  · exact fc2cl_42
  · exact fc2cl_43
  · exact fc2cl_44
  · exact fc2cl_45
  · exact fc2cl_46
  · exact fc2cl_47
  · exact fc2cl_48
  · exact fc2cl_49
  · exact fc2cl_50
  · exact fc2cl_51
  · exact fc2cl_52
  · exact fc2cl_53
  · exact fc2cl_54
  · exact fc2cl_55
  · exact fc2cl_56
  · exact fc2cl_57
  · exact fc2cl_58
  · exact fc2cl_59
  · exact fc2cl_60
  · exact fc2cl_61
  · exact fc2cl_62
  · exact fc2cl_63

end ErdosNesetrilDelta4.Appendix.Fast
