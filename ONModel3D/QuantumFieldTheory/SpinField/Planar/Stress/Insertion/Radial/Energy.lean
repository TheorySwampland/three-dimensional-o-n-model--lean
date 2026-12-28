module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Semigroup

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Differentiating a compressed radial orbit. The upper bound on the
dilation form follows from the midpoint inequality along the logarithmic
radius, by successively bisecting one chord. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

private theorem chord {f : ℝ → ℝ} {a w : ℝ} (hw : 0 < w) (ha : HasDerivAt f a 0)
    (h : ∀ x, 0 < x → x ≤ w → 2 * f (x/2) ≤ f 0 + f x) :
    a ≤ (f w - f 0)/w := by
  let r : ℕ → ℝ := fun n => (1/2)^n * w
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hm (n : ℕ) : r n ≤ w :=
    mul_le_of_le_one_left hw.le (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : Tendsto r atTop (𝓝[>] (0:ℝ)) := by
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const w
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using he,
      Eventually.of_forall hr⟩
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp ha).2.comp ht)
    (Eventually.of_forall fun n => ?_)
  change slope f 0 (r n) ≤ _
  induction n with
  | zero => simp [slope_def_field,r]
  | succ n ih =>
    refine le_trans ?_ ih
    have he : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
    rw [he,slope_def_field,slope_def_field,sub_zero,sub_zero]

    rw [div_le_div_iff₀ (half_pos (hr n)) (hr n)]
    linarith only [mul_le_mul_of_nonneg_right (h _ (hr n) (hm n)) (hr n).le]

theorem S_deriv_one (hc : G.IsConformal (fun _ => Δ)) (p : Raw) :
    HasDerivAt (fun t => S G Δ t p) (lin (Word.D G Δ) p) 1 := by
  simp only [S,lin_combine]
  exact combine_deriv hc _ _

theorem S_deriv (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t) (p : Raw) :
    HasDerivAt (fun s => S G Δ (Real.exp s * t) p)
      (lin (Word.D G Δ) (shrink Δ ht p)) 0 := by
  have h := (S_deriv_one hc (shrink Δ ht p)).scomp_of_eq 0 (Real.hasDerivAt_exp 0)
    Real.exp_zero.symm
  rw [Real.exp_zero,one_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    (S_shrink G Δ ht (Real.exp_pos s) p).symm)

theorem S_deriv_norm (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t) (p : Raw) :
    HasDerivAt (fun s => ‖S G Δ (Real.exp s * t) p‖ ^ 2)
      (2 * ⟪S G Δ t p, lin (Word.D G Δ) (shrink Δ ht p)⟫_ℝ) 0 := by
  have hd := S_deriv hc ht p
  have he := hd.inner ℝ hd
  rw [Real.exp_zero, one_mul, real_inner_comm (S G Δ t p), ← two_mul] at he
  simpa only [real_inner_self_eq_norm_sq] using he

theorem S_midpoint (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (p : Raw) {x : ℝ} (hx : 0 < x) (hs : UnitRadius (Real.exp x * t)) :
    2 * ‖S G Δ (Real.exp (x/2) * t) p‖^2 ≤
      ‖S G Δ t p‖^2 + ‖S G Δ (Real.exp x * t) p‖^2 := by
  have hu : UnitRadius (Real.exp (x/2) * t) :=
    ⟨mul_pos (Real.exp_pos _) ht.1,
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (half_le_self hx.le)) ht.1.le).trans hs.2⟩
  have he : Real.exp (x/2) * t * (Real.exp (x/2) * t) = t * (Real.exp x * t) := by
    rw [mul_mul_mul_comm, ← Real.exp_add, add_halves]
    ring
  have hn := sq_nonneg ‖S G Δ t p - S G Δ (Real.exp x * t) p‖
  rw [norm_sub_sq_real, S_inner hc ht hs] at hn
  rw [← real_inner_self_eq_norm_sq, S_inner hc hu hu, he]
  linarith only [hn]

theorem energy_chord (hc : G.IsConformal (fun _ => Δ))
    (ht : UnitRadius t) {w : ℝ} (hw : 0 < w) (hs : UnitRadius (Real.exp w * t)) (p : Raw) :
    (2*w) * ⟪S G Δ t p, lin (Word.D G Δ) (shrink Δ ht p)⟫_ℝ ≤
      ‖S G Δ (Real.exp w * t) p‖^2 - ‖S G Δ t p‖^2 := by
  have h := chord hw (S_deriv_norm hc ht p) (by
    intro x hx hx'
    rw [Real.exp_zero,one_mul]

    exact S_midpoint hc ht p hx ⟨mul_pos (Real.exp_pos _) ht.1,
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx') ht.1.le).trans hs.2⟩)
  rw [Real.exp_zero, one_mul, le_div_iff₀ hw] at h
  linarith only [h]

theorem energy_bound (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) {w : ℝ} (hw : 0 < w) (hs : UnitRadius (Real.exp w * t)) (p : Raw) :
    (2*w) * ⟪S G Δ t p, lin (Word.D G Δ) (shrink Δ ht p)⟫_ℝ ≤ ‖lift G Δ p‖^2 := by
  have h := energy_chord hc ht hw hs p
  have hn := pow_le_pow_left₀ (norm_nonneg _) (S_contract hc hb hs p) 2
  linarith only [h, hn, sq_nonneg ‖S G Δ t p‖]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
