module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Barrier
import Mathlib.Analysis.Calculus.MeanValue

/-! A pointwise lower bound on every center charge propagates to half
the same bound, with weight exponential in the remaining total radius.
This compares the moving label at a fixed finite graph without assuming
a contraction of its unweighted coupling matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step

open StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E : Type} [DecidableEq I] [Fintype E] (g : Graph I E)

def rate : ℝ := 4 * ∑ e, g.coupling e

omit [DecidableEq I] in
theorem rate_nonneg : 0 ≤ rate g :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => g.nonneg e)

private theorem pair_lower (a : I) {x : I → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hx : ∀ i, -(2*M) ≤ x i) (i j : I) : -(4*M) ≤ pair a x i j := by
  have he (u v : I) : -(2*M) ≤ (Pi.single a 1 : I → ℝ) u * x v := by
    by_cases hu : u = a
    · simpa only [hu,Pi.single_eq_same,one_mul] using hx v
    rw [Pi.single_eq_of_ne hu,zero_mul]
    exact neg_nonpos.mpr (by positivity)
  unfold pair
  linarith only [he i j,he j i]

private theorem terms_lower (p : XY.Charge I) (l : List I) (a : I)
    {F : XY.Charge I → List I → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hs : 0 ≤ F p (l.erase a))
    (hm : ∀ (q : XY.Charge I) (j : I), -M ≤ F q (j::l)) :
    -(rate g * M) ≤ terms g p l a F := by
  unfold terms
  refine le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) hs) ?_
  calc
    _ = ∑ e, g.coupling e * -(4*M) := by
      rw [← Finset.sum_mul,rate]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (g.nonneg _)
      refine pair_lower a hM (fun i => ?_) _ _
      rw [move,two_mul,neg_add]
      exact add_le_add (hm _ _) (hm _ _)

variable [Fintype I] {c : ℝ} {P : Pay I}

private theorem deriv_update (r : I → ℝ) (p : XY.Charge I) (l : List I) (a : I) (t : ℝ) :
    HasDerivAt (fun s => read g c P (Function.update r a s) p (a::l))
      (t * terms g p l a (read g c P (Function.update r a t))) t := by
  have h := (read_deriv g c P p l a (Function.update r a t)).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have he (s : ℝ) : Function.update r a t + (s - t) • Pi.single a (1:ℝ) =
      Function.update r a s := by
    funext i
    by_cases hi : i = a
    · simp [hi]
    · simp [hi]
  simpa only [Function.comp_def,he,Function.update_self,mul_one] using h

def weight (r : I → ℝ) : ℝ :=
  Real.exp (2 * rate g * ∑ i, r i)

omit [DecidableEq I] in
theorem weight_one {r : I → ℝ} (h₀ : 0 ≤ r) : 1 ≤ weight g r :=
  Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (rate_nonneg g))
    (Finset.sum_nonneg fun i _ => h₀ i))

private theorem deriv_weight (r : I → ℝ) (a : I) (t C : ℝ) :
    HasDerivAt (fun s => C / 2 * weight g (Function.update r a s))
      (rate g * (C * weight g (Function.update r a t))) t := by
  simp only [weight,Prediction.Path.total_update]
  refine (((((hasDerivAt_id' t).add_const (∑ j ∈ Finset.univ.erase a, r j)).const_mul
    (2 * rate g)).exp).const_mul (C / 2)).congr_deriv ?_
  ring

/-- The induction on removed labels supplies the nonnegative stopping term.
At each continuation two orientations of the edge are allowed. -/
theorem improve (l : List I) (hs : ∀ (r : I → ℝ), 0 ≤ r → r ≤ 1 →
    ∀ (p : XY.Charge I) (a : I), 0 ≤ read g c P r p (l.erase a))
    {C : ℝ} (hc : 0 ≤ C) (hm : ∀ (r : I → ℝ), 0 ≤ r → r ≤ 1 →
      ∀ (p : XY.Charge I) (a : I), -(C * weight g r) ≤ read g c P r p (a::l))
    (r : I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (p : XY.Charge I) (a : I) :
    -(C / 2 * weight g r) ≤ read g c P r p (a::l) := by
  let u := Function.update r a
  let f := fun t => read g c P (u t) p (a::l) + C / 2 * weight g (u t)
  let d := fun t => t * terms g p l a (read g c P (u t)) + rate g * (C * weight g (u t))
  have hd (t : ℝ) : HasDerivAt f (d t) t :=
    (deriv_update g r p l a t).add (deriv_weight g r a t C)
  have hmon : MonotoneOn f (Set.Icc 0 (r a)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (r a))
      (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
      (f' := d) (fun t _ => (hd t).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ := interior_subset ht
    have hu : 0 ≤ u t := Sector.update_nonneg h₀ a ht₀
    have hv : u t ≤ 1 := (Sector.update_le r a ht₁).trans h₁
    have hw : 0 ≤ C * weight g (u t) := mul_nonneg hc (Real.exp_pos _).le
    have h := terms_lower g p l a hw (hs _ hu hv p a) (hm _ hu hv)
    have ht' : t ≤ 1 := ht₁.trans (h₁ a)
    have hh := mul_le_of_le_one_left (mul_nonneg (rate_nonneg g) hw) ht'
    unfold d
    linarith only [mul_le_mul_of_nonneg_left h ht₀,hh]
  have hz : 0 ≤ f 0 := by
    have he : read g c P (u 0) p (a::l) = 0 := by
      simp [read,word,first,u]
    dsimp only [f]
    rw [he,zero_add]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hf := hz.trans (hmon (Set.left_mem_Icc.mpr (h₀ a)) (Set.right_mem_Icc.mpr (h₀ a))
    (h₀ a))
  simp only [f,u,Function.update_eq_self] at hf
  linarith only [hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step
end
