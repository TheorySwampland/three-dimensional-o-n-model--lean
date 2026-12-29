module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The four entries of a two-by-two Wick block have
vertex weights larger than one. The product of these weights is the
permanent. This avoids a short edge in a same-sign pair, even when the
two labels are on the same lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

theorem bipartite {x y z t : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (ht : 1 ≤ t) :
    ∃ a b c d : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
      x ≤ a*c ∧ y ≤ a*d ∧ z ≤ b*c ∧ t ≤ b*d ∧ a*b*c*d = x*t + y*z := by
  let a := min x y
  let c := x/a
  let d := y/a
  have ha : 1 ≤ a := le_min hx hy
  have hv : 0 < a := zero_lt_one.trans_le ha
  have hc : 1 ≤ c := (one_le_div hv).mpr (min_le_left ..)
  have hd : 1 ≤ d := (one_le_div hv).mpr (min_le_right ..)
  have hcp := zero_lt_one.trans_le hc
  have hdp := zero_lt_one.trans_le hd
  refine ⟨a,z/c+t/d,c,d,ha,?_,hc,hd,?_,?_,?_,?_,?_⟩
  · rcases min_choice x y with he|he
    · have hm : c = 1 := by rw [show c = x/a by rfl,show x = a from he.symm,div_self hv.ne']
      rw [hm,div_one]
      exact hz.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans ht) hdp.le))
    have hm : d = 1 := by rw [show d = y/a by rfl,show y = a from he.symm,div_self hv.ne']
    rw [hm,div_one]
    exact ht.trans (le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hz) hcp.le))
  · exact (mul_div_cancel₀ x hv.ne').symm.le
  · exact (mul_div_cancel₀ y hv.ne').symm.le
  · rw [← div_le_iff₀ hcp]
    exact le_add_of_nonneg_right (div_nonneg (zero_le_one.trans ht) hdp.le)
  · rw [← div_le_iff₀ hdp]
    exact le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hz) hcp.le)
  · have hxc : a*c = x := mul_div_cancel₀ _ hv.ne'
    have hyd : a*d = y := mul_div_cancel₀ _ hv.ne'
    rw [← hxc,← hyd]
    field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
