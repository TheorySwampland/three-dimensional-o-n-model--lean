module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Area
public import Mathlib.MeasureTheory.Integral.Pi

/-! A chart integral identity for one point transports any
integrable word. Slicing off the first coordinate leaves a
pointwise identity for the other coordinates, even at exceptional
slices of a signed integrand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

structure Chart (g : Point 2 → Point 2) (k : Point 2 → ℝ) : Prop where
  positive : ∀ᵐ x ∂volume, 0 < k x
  injective : InjOn g {x | 0 < k x}
  integral : ∀ f : Point 2 → ℝ, (∫ x, f x) = ∫ x, k x ^ 3 * f (g x)

variable {n : ℕ} {g : Point 2 → Point 2} {k : Point 2 → ℝ}

def slice (f : Config 2 (n+1) → ℝ) (x : Config 2 n) :=
  ∫ y : Point 2, f (Fin.cons y x)

theorem slice_integral {f : Config 2 (n+1) → ℝ} (hf : Integrable f) :
    Integrable (slice f) ∧ (∫ x, f x) = ∫ x, slice f x := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
  let c : Point 2 × Config 2 n → Config 2 (n+1) := fun p => Fin.cons p.1 p.2
  have he : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm = c := by
    funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq, c]
  have hi : Integrable (f ∘ c) ((volume : Measure (Point 2)).prod volume) := by
    rw [← he]
    exact hp.integrable_comp_of_integrable hf
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← hp.integral_comp' f, he]
  exact integral_prod_symm _ hi

theorem Chart.family (h : Chart g k) {f j : Config 2 n → ℝ}
    (hf : Integrable f) (hj : Integrable j)
    (he : ∀ x, (∀ i, 0 < k (x i)) → j x = (∏ i, k (x i)^3) * f (g ∘ x)) :
    (∫ x, f x) = ∫ x, j x := by
  induction n with
  | zero =>
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hx := he x (fun i => Fin.elim0 i)
    rw [show g ∘ x = x by funext i; exact Fin.elim0 i, Fin.prod_univ_zero, one_mul] at hx
    exact hx.symm
  | succ n ih =>
    obtain ⟨hi, ei⟩ := slice_integral hf
    obtain ⟨hl, el⟩ := slice_integral hj
    rw [ei, el]
    refine ih hi hl fun x hx => ?_
    unfold slice
    rw [h.integral (fun z => f (Fin.cons z (g ∘ x))), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h.positive] with y hy
    have hs (i : Fin (n+1)) : 0 < k ((Fin.cons y x : Config 2 (n+1)) i) := by
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hy
      | succ i => simpa only [Fin.cons_succ] using hx i
    rw [he _ hs, Fin.comp_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, mul_left_comm]

open Motion

theorem chart_mapped (t : ℝ) {s : ℝ} (hs : 0 < s) (x : Point 2) (u : ℝ) :
    Chart (mapped t s x u) (multiplier t s x u) := by
  have ha := chartScale_pos t hs x
  refine ⟨(denominator_ae (atPoint s x) u).mono fun _ h => multiplier_pos t hs h,
    fun z hz w hw he => ?_, fun f => ?_⟩
  · have hv := congrArg (fun p => path (atPoint s x) ((chartScale t s x)⁻¹ • p) (-u)) he
    simpa only [mapped, inv_smul_smul₀ ha.ne', path_reverse (denom_of_multiplier hz),
      path_reverse (denom_of_multiplier hw)] using hv
  have hi : (∫ w, f w) = chartScale t s x ^ 3 * ∫ w, f (chartScale t s x • w) := by
    have hh := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Point 2))
      (fun w => f (chartScale t s x • w)) ha.le
    simpa only [smul_inv_smul₀ ha.ne', show Module.finrank ℝ (Point 2) = 3 by simp [Point],
      smul_eq_mul] using hh
  rw [hi, ← integral_path (atPoint s x) u (fun w => f (chartScale t s x • w)),
    ← integral_const_mul]
  simp only [mapped, multiplier, div_eq_mul_inv, mul_pow, mul_assoc]

open Equator.Quiet.Sphere (turn factor weight_turn factor_pos weight_pos turn_twice integral_turn)

theorem chart_turn (a : Point 2) : Chart (turn a) (Equator.Quiet.Sphere.factor a) := by
  have ha := (volume : Measure (Point 2)).ae_ne a
  refine ⟨ha.mono fun _ h => Equator.Quiet.Sphere.factor_pos h, (show Function.Involutive (turn a) from
    turn_twice a).injective.injOn, fun f => ?_⟩
  let W := Equator.Quiet.Sphere.weight 3
  have hv (x) : 0 < W x := Equator.Quiet.Sphere.weight_pos _ _
  refine Eq.trans ?_ ((integral_turn a (fun x => f x / W x)).symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    exact (mul_div_cancel₀ _ (hv x).ne').symm
  refine integral_congr_ae ?_
  filter_upwards [ha] with x hx
  have hw : W (turn a x) * Equator.Quiet.Sphere.factor a x ^ 3 = W x := by
    rw [← Real.rpow_natCast]
    exact Equator.Quiet.Sphere.weight_turn 3 hx
  change W x * (f (turn a x) / W (turn a x)) = _
  rw [← hw, mul_comm (W _), mul_assoc, mul_div_cancel₀ _ (hv _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
