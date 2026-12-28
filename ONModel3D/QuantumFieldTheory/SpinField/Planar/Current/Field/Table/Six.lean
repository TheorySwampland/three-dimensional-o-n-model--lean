module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Corner

/-! The extra ordinary partners at two nearby auxiliary sites can be
retained in one six-label table. The expansion factor depends only on
the ratio of the two ordinary bounds in the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table

open NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Decay.Growth (table triple radius_comm)
open Charge.Tail (radius)

variable {h g G B : ℝ} {r : ℕ} {x y u v : Site}

def factor (t : ℝ) := 1 + 8*t^3 + (2+64*t^4)*t^2

theorem factor_one {t : ℝ} (ht : 0 < t) : 1 ≤ factor t :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ 8*t^3)).trans
    (le_add_of_nonneg_right (by positivity))

theorem three_price (hh : 0 < h) (hs : Shell h r g G B)
    (hu : r ≤ radius (u-x)) (hv : r ≤ radius (v-x)) :
    triple 0 1 (state h) x u v ≤ factor (G/g) * B * g := by
  have hp := hs.small
  have hB := hs.harmonic
  have hq := hs.large
  have ht : 8 * (G/g)^3 ≤ factor (G/g) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  refine (corners hh hs hu hv).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hB.le) hp.le))
  exact le_of_eq (by field_simp)

theorem six_price (hh : 0 < h) (hs : Shell h r g G B)
    (hxy : r ≤ radius (y-x)) (huv : r ≤ radius (v-u))
    (hxv : r ≤ radius (v-x)) (huy : r ≤ radius (y-u))
    (hl : g ≤ twoPoint (state h) (y-x)) :
    table 0 1 (state h) {x,x,u} {v,y,y} ≤ (factor (G/g) * B)^2 * g := by
  have hp := hs.small
  have hB := hs.harmonic
  have hq := hs.large
  have ht := div_pos hq hp
  have h₁ := wick_bound hh hs huv hxv huy hxy
  have h₂ := hs.double (x-y) (by rw [radius_comm]; exact hxy)
  have h₃ := corners hh hs (x := y) (y := u) (z := x)
    (by rw [radius_comm]; exact huy) (by rw [radius_comm]; exact hxy)
  have h₄ := corners hh hs hxv hxy
  have hk : 0 ≤ Charge.kernel (state h) (x-y) :=
    (mul_nonneg zero_le_two (sine_bounds hh _).1).trans (sine_neutral hh _)
  have he := (six hh x y u v).trans (add_le_add (mul_le_mul h₁ h₂ hk (by positivity))
    (mul_le_mul h₃ h₄ (triangle_nonneg hh _ _ _) (by positivity)))
  have hf : (2 + 64*(G/g)^4)*(G/g)^2 ≤ factor (G/g)^2 := by
    refine le_trans (b := factor (G/g)) (le_add_of_nonneg_left (by positivity)) ?_
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans (factor_one ht)) (factor_one ht)
  apply le_of_mul_le_mul_right _ hp
  refine ((mul_le_mul_of_nonneg_left hl (Trail.word_nonneg hh _ _)).trans he).trans ?_
  rw [mul_pow (factor _) B,mul_assoc (factor _ ^ 2),mul_assoc (factor _ ^ 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (by positivity))
  exact le_of_eq (by field_simp; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table
end
