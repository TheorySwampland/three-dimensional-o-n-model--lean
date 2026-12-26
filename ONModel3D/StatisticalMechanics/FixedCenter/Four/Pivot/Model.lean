module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Shift

/-! Differentiating the damping term on an unobserved outer
axis gives the penalty of the real-to-virtual pair comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

open Function (update)

theorem f_step (β : ℝ) (p : Site →+ T) (hd : Distinct a b c d) (s h : ℝ)
    (S : Finset T) (ξ : S → ℝ) (i : Vertex T) (y : Vertex T → SpinSpace N) (t : ℝ) :
    f β p a b s h c S ξ (update y i (y i + t • EuclideanSpace.single d 1)) =
      Real.exp (-(load s i * (2 * t * y i d + t^2))) * f β p a b s h c S ξ y := by
  rw [f_change β p a b s h hd.cd.symm, g_change, outside_step hd.ad hd.bd, add_sub_cancel_left, f]
  ring

theorem f_slope (β : ℝ) (p : Site →+ T) (hd : Distinct a b c d) (s h : ℝ)
    (S : Finset T) (ξ : S → ℝ) :
    Pair.Derivative d (f β p a b s h c S ξ)
      (fun i y => -load (2*s) i * y i d * f β p a b s h c S ξ y) := by
  intro i y
  have hu : HasDerivAt (fun t : ℝ => 2*t * y i d + t^2) (2 * y i d) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (y i d)).fun_add
      (hasDerivAt_pow 2 0)
  have hv := (((hu.const_mul (load s i)).neg).exp).mul_const (f β p a b s h c S ξ y)
  simp only [f_step β p hd]
  refine hv.congr_deriv ?_
  have he : load (2*s) i = 2 * load s i := by cases i <;> simp [load]
  simp only [he, Pi.neg_apply, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, neg_zero, Real.exp_zero]
  ring

theorem model (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d) (hs : 0 ≤ s) (h : ℝ)
    (S : Finset T) (ξ : S → ℝ) :
    Bridge.Model (J β p) (u a h) (f β p a b s h c S ξ) b d (load (2*s)) :=
  ⟨J_symm _ _, J_nonneg hβ _, f_smooth _ _ _ _ _ _ _ _ _,
    fun y => (f_pos _ _ _ _ _ _ _ _ _ y).le, f_flat β p a s h hd.bc S ξ,
    f_blind_of_ne β p a b s h hd.cd.symm S ξ, hd.bd, u_other hd.ab h, u_other hd.ad h,
    f_slope β p hd s h S ξ, load_nonneg (mul_nonneg zero_le_two hs)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
