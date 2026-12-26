module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Pay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Size
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Upper

/-! Choose a dyadic gap for each narrow pair before passing to the
field limit. Keep the second lattice estimate available at every
admissible inner scale, independent of the first gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Scaling Scaling.Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

theorem narrow (h : Data ν S z μ Δ α) : ∃ C : ℝ, 0 < C ∧ Narrow ν z α C := by
  obtain ⟨L,hL,hsize⟩ := size h
  obtain ⟨C,hC,hup⟩ := Split.upper h.toMagnetic
  obtain ⟨_,B,_,hB,hb⟩ := Sample.density h.toMagnetic
  let R := C * B^2 * L
  have hR : 0 < R := by unfold R; positivity
  let T := max R (R*L)
  have hT : 0 < T := hR.trans_le (le_max_left ..)
  refine ⟨T,hT,?_⟩
  intro x y u v hs hu
  have hd := Real.rpow_nonneg (d_nonneg u v) α
  have he := Real.rpow_nonneg (d_nonneg x y) α
  by_cases hp : x = y ∨ u = v
  · rw [F, ite_eq_left hp]
    exact ⟨mul_nonneg hT.le hd, fun _ => mul_nonneg (mul_nonneg hT.le hd) he⟩
  obtain ⟨hx',hu'⟩ := not_or.mp hp
  have ht := four_limit h (hs.cross one_pos) hx' hu'
  obtain ⟨m,hm,hsu⟩ := hsize hu' hu
  have hgrid : ∀ᶠ j : ℕ in atTop,
      four ν z j x y u v ≤ R * d u v ^ α ∧
      ∀ k : ℕ, k+5 ≤ j → ‖site j x - site j y‖ ≤ (2:ℝ)^k →
        Split.rate ν j / Split.rate ν k ≤ L * d x y ^ α →
          four ν z j x y u v ≤ R*L * d u v ^ α * d x y ^ α := by
    filter_upwards [eventually_ge_atTop m, hb, hsu, band hs.1, band hs.2.1, band hs.2.2.1,
      band hs.2.2.2] with j hj hb' hv hxu hxv hyu hyv
    obtain ⟨ha,_,ha'⟩ := hup (j-m) j (by omega) _ _ _ _ hxu hxv hyu hyv hv.1
    constructor
    · exact (pay h.free hC hB (mul_nonneg hL.le hd) hb'.2 hv.2 ha).trans_eq (mul_assoc ..).symm
    · intro k hk hk' hk''
      refine (pay_two h.free hC hB (mul_nonneg hL.le hd) (mul_nonneg hL.le he)
        hb'.2 hv.2 hk'' (ha' k hk hk')).trans_eq ?_
      unfold R
      ac_rfl
  constructor
  · exact (le_of_tendsto ht (hgrid.mono fun _ hj => hj.1)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hd)
  · intro hx
    obtain ⟨n,hn,hsx⟩ := hsize hx' hx
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop n, hsx, hgrid] with j hj hw hg
    exact (hg.2 (j-n) (by omega) hw.1 hw.2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hd) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
