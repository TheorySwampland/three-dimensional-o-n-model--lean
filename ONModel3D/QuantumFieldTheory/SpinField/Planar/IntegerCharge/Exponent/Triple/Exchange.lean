module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Auxiliary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Right
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Left

/-! Combine the single remote leg in the first column with both
remote labels in the second. The auxiliary dipole pays for the
background, leaving the common remote cost and three local marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion (Slope)

variable {ν : State}

theorem exchange (ρ : Slope) (hν : IsFreeBoundaryState betaChi ν) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ Exchange ρ ν K C := by
  obtain ⟨C,hC,hleft⟩ := Fusion.Estimate.Triple.left hν
  obtain ⟨D,hD,hright⟩ := right hν K hK
  have hp := zero_lt_one.trans_le hK
  refine ⟨12 * K^2 * C * D, by positivity, ?_⟩
  intro i j k M x t u v y z w m L g h hk hm hw hprice hdrop he
  have ha := mass_pos hν j
  have hb := rate_pos hν i
  have hd := Threshold.axial_pos hν (2^k)
  have hdata := g.data hν h hK hk hw
  exact total hν hp ha hb hd hm h.pos hC hD hprice
    (background_lower hν g hp ha hdata hdrop)
    (hleft (mul_pos hp ha).le g.original.nodup g.original.avoid g.location he)
    (hright ha hb hd hm h.pos hdata)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
