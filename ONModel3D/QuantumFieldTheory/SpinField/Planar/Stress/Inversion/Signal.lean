module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Harmonic

/-! A stationary antipodal curve with a small acceleration deficit has
the same squared chords as a pure frequency-two curve up to an explicit
error. No Fourier expansion is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion

open Filter Real
open scoped RealInnerProductSpace Topology

open Shear.Angle (Stationary acceleration)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f v a : ℝ → E}


theorem velocity_bound (hs : Stationary f) (hp : ∀ t, f (t + π) = f t)
    (hd : ∀ t, HasDerivAt f (v t) t) (ha : ∀ t, HasDerivAt v (a t) t)
    {T : ℝ} (hT : 0 ≤ T) :
    |⟪v 0, v T⟫ - ‖v 0‖ ^ 2 * cos (2 * T)| ≤ deficit v a / 2 * T := by
  have hv := stationary_deriv hs hd
  have hg (t : ℝ) : HasDerivAt (fun s => ⟪v 0, v s⟫) (-⟪a 0, v t⟫) t := by
    have he := (hasDerivAt_const t (v 0)).inner ℝ (ha t)
    rw [inner_zero_left, add_zero, eq_neg_of_add_eq_zero_left (stationary_skew hv ha 0 t)] at he
    exact he
  have hw (t : ℝ) : HasDerivAt (fun s => -⟪a 0, v s⟫) (-⟪a 0, a t⟫) t := by
    have he := (hasDerivAt_const t (a 0)).inner ℝ (ha t)
    rw [inner_zero_left, add_zero] at he
    exact he.neg
  have hq (t : ℝ) : |-⟪a 0, a t⟫ + 4 * ⟪v 0, v t⟫| ≤ deficit v a := by
    rw [neg_add_eq_sub, abs_sub_comm]
    exact deficit_cross hs hp hd ha t
  have h := harmonic_bound hg hw (by rw [stationary_normal hv ha, neg_zero]) hq hT
  rwa [real_inner_self_eq_norm_sq] at h

theorem chord_bound (hs : Stationary f) (hp : ∀ t, f (t + π) = f t)
    (hd : ∀ t, HasDerivAt f (v t) t) (ha : ∀ t, HasDerivAt v (a t) t)
    {T : ℝ} (hT : 0 ≤ T) :
    |‖f T - f 0‖ ^ 2 - ‖v 0‖ ^ 2 * sin T ^ 2| ≤ deficit v a * T ^ 3 := by
  let g (t : ℝ) := 2 * (⟪f 0, f 0⟫ - ⟪f 0, f t⟫) - ‖v 0‖ ^ 2 * sin t ^ 2
  let w (t : ℝ) := 2 * ⟪v 0, f t⟫ - ‖v 0‖ ^ 2 * sin (2 * t)
  let b (t : ℝ) := 2 * (⟪v 0, v t⟫ - ‖v 0‖ ^ 2 * cos (2 * t))
  have hg (t : ℝ) : HasDerivAt g (w t) t := by
    have h := ((((hasDerivAt_const t (f 0)).inner ℝ (hd t)).const_sub ⟪f 0, f 0⟫).const_mul 2).sub
      (((hasDerivAt_sin t).pow 2).const_mul (‖v 0‖ ^ 2))
    unfold g w
    convert h using 1
    rw [inner_zero_left, add_zero, eq_neg_of_add_eq_zero_left (stationary_skew hs hd 0 t),
      sin_two_mul]
    norm_num
  have hw (t : ℝ) : HasDerivAt w (b t) t := by
    have h := (((hasDerivAt_const t (v 0)).inner ℝ (hd t)).const_mul 2).sub
      (((hasDerivAt_id' t).const_mul 2).sin.const_mul (‖v 0‖ ^ 2))
    unfold w b
    convert h using 1
    rw [inner_zero_left]
    ring
  have hb (t : ℝ) (ht : 0 ≤ t) : |b t| ≤ deficit v a * t := by
    unfold b
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    exact (mul_le_mul_of_nonneg_left (velocity_bound hs hp hd ha ht) (zero_lt_two' ℝ).le).trans_eq
      (by ring)
  have h := twice_bound hg hw (by simp [g]) (by simp [w, stationary_normal hs hd 0])
    (deficit_nonneg hs hp hd ha) hb hT
  have he : ‖f T - f 0‖ ^ 2 = 2 * (⟪f 0, f 0⟫ - ⟪f 0, f T⟫) := by
    rw [norm_sub_sq_real, hs.norm T, real_inner_self_eq_norm_sq, real_inner_comm (f 0)]
    ring
  rw [he]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion
end
