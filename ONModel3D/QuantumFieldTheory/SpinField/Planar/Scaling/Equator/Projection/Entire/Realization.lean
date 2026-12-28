module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Weak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The pulse derivative on the original invariant domain

The dense analytic words control all scalar derivatives by adjointness.
Integrating the resulting continuous vector-valued function yields the
strong derivative on arbitrary common-domain vectors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System

open Critical QFTInfra.WightmanAxiom Filter Complex MeasureTheory NonzeroQFT
open scoped InnerProductSpace Topology

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E (Fin 2)} (S : System J P) (p : Letter P)

theorem pulse_zero : S.pulse p 0 = 1 := by
  refine ContinuousLinearMap.ext_on S.total ?_
  rintro _ ⟨u,rfl⟩
  rw [S.pulse_apply, solution_zero]
  rfl

theorem continuous (x : E) : Continuous fun t => S.pulse p t x := by
  have hc (y : E) (hy : y ∈ Submodule.span ℂ (Set.range (vector J (P := P)))) :
      Continuous fun t => S.pulse p t y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,rfl⟩ := hy
      simp only [S.pulse_apply]
      exact continuous_iff_continuousAt.mpr fun t => (S.solution_derivative p u t).continuousAt
    | zero => simp only [map_zero]; exact continuous_const
    | add _ _ _ _ ha hb => simp only [map_add]; exact ha.add hb
    | smul c _ _ ha => simp only [map_smul]; exact ha.const_smul c
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (S.total x)
  have h : TendstoUniformly (fun n t => S.pulse p t (v n)) (fun t => S.pulse p t x) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    intro t
    have he : dist (S.pulse p t x) (S.pulse p t (v n)) = dist x (v n) :=
      ((S.gram p t).isometry S.total).dist_map _ _
    rwa [he, dist_comm]
  exact h.continuous (Eventually.of_forall fun n => hc _ (hv n)).frequently

include S in
theorem transfer (u : List (Letter P)) (x : J.domain) (t : ℝ) :
    ⟪solution J p u 1 t, x.val⟫_ℂ =
      ⟪solution J p u 0 t, (field J p.1 p.2.val x).val⟫_ℂ := by
  let z := (t : ℂ) * I
  change (innerSLFlip ℂ x.val) (insertionAnalyticVector (iterate J p u) 1 z) =
    (innerSLFlip ℂ (field J p.1 p.2.val x).val) (insertionAnalyticVector (iterate J p u) 0 z)
  rw [insertionAnalyticVector, insertionAnalyticVector,
    ContinuousLinearMap.map_tsum _ (S.series.single p u 1 z).of_norm,
    ContinuousLinearMap.map_tsum _ (S.series.single p u 0 z).of_norm]
  refine tsum_congr fun n => ?_
  change ⟪coeff t n • iterate J p u (n+1), x.val⟫_ℂ =
    ⟪coeff t n • iterate J p u n, (field J p.1 p.2.val x).val⟫_ℂ
  rw [inner_smul_left, inner_smul_left]
  simp only [iterate, vector, List.replicate_succ, List.cons_append, state_cons, S.symmetric]

theorem matrix (u : List (Letter P)) (x : J.domain) (t : ℝ) :
    HasDerivAt (fun s => ⟪vector J u, S.pulse p s x.val⟫_ℂ)
      ⟪vector J u, S.pulse p t (I • (field J p.1 p.2.val x).val)⟫_ℂ t := by
  have he (s : ℝ) (y : E) : ⟪vector J u, S.pulse p s y⟫_ℂ =
      ⟪solution J p u 0 (-s), y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      S.pulse_star, S.pulse_apply]
  simp only [he]
  have h := (S.solution_derivative p u (-t)).scomp t (hasDerivAt_id' t).neg
  apply (h.inner ℂ (hasDerivAt_const t x.val)).congr_deriv
  simp only [neg_smul, one_smul, inner_zero_right, zero_add, inner_neg_left,
    inner_smul_left, inner_smul_right, conj_I, neg_mul, neg_neg, S.transfer]

theorem strong_derivative (x : J.domain) :
    HasDerivAt (fun t => S.pulse p t x.val) (I • (field J p.1 p.2.val x).val) 0 := by
  let y := I • (field J p.1 p.2.val x).val
  let F := fun t => S.pulse p t y
  have hc : Continuous F := S.continuous p y
  have he (t : ℝ) : (∫ s in (0:ℝ)..t, F s) = S.pulse p t x.val - x.val := by
    suffices h : innerSLFlip ℂ (∫ s in (0:ℝ)..t, F s) =
        innerSLFlip ℂ (S.pulse p t x.val - x.val) from
      ext_inner_left ℂ fun z => DFunLike.congr_fun h z
    refine ContinuousLinearMap.ext_on S.total ?_
    rintro _ ⟨u,rfl⟩
    let L := innerSL ℂ (vector J u)
    change L (∫ s in (0:ℝ)..t, F s) = L (S.pulse p t x.val - x.val)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => L (S.pulse p s x.val)) (f' := fun s => L (F s))
      (fun s _ => S.matrix p u x s) ((L.continuous.comp hc).intervalIntegrable 0 t)
    rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t), map_sub, h,
      S.pulse_zero, one_apply_eq_self]
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h₀ : F 0 = y := by simp only [F, S.pulse_zero, one_apply_eq_self]
  rw [h₀] at h
  apply (h.add_const x.val).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => sub_eq_iff_eq_add.mp (he t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System
end

/-!
## Weak commutation for all local tests

Differentiate commutation with the analytic exponentials on the
original domain. Approximation in the one-point Schwartz topology
extends the identity separately in each compact region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex
open scoped InnerProductSpace

variable {P : Set RealTest} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {J : JointField 2 E (Fin 2)} (S : System J P)
    {D V : Set (Point 2)} {M : VonNeumannAlgebra E}

theorem weak (p : Letter P) (hm : ∀ t, S.pulse p t ∈ M) : Weak J M p.1 p.2.val := by
  intro B hb u v
  have he (t : ℝ) : ⟪B u.val, S.pulse p t v.val⟫_ℂ =
      ⟪B (S.pulse p (-t) u.val), v.val⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      S.pulse_star, ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hb _ (hm _)]
    rfl
  have hd : HasDerivAt (fun t => S.pulse p (-t) u.val)
      (-(I • (field J p.1 p.2.val u).val)) 0 := by
    have h₀ : HasDerivAt (fun t => S.pulse p t u.val)
        (I • (field J p.1 p.2.val u).val) (-(0:ℝ)) := by
      rw [neg_zero]; exact S.strong_derivative p u
    simpa only [Function.comp_def, neg_smul, one_smul] using
      h₀.scomp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have h₁ := HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) (B u.val)) (S.strong_derivative p v)
  have h₂ := HasDerivAt.inner ℂ ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd)
    (hasDerivAt_const (0:ℝ) v.val)
  simp only [he, inner_zero_left, inner_zero_right, add_zero, zero_add] at h₁ h₂
  have h := h₁.unique h₂
  change ⟪B u.val, I • (field J p.1 p.2.val v).val⟫_ℂ =
    ⟪B (-(I • (field J p.1 p.2.val u).val)), v.val⟫_ℂ at h
  rw [map_neg, map_smul, inner_neg_left, inner_smul_right, inner_smul_left, conj_I,
    neg_mul, neg_neg] at h
  exact mul_left_cancel₀ I_ne_zero h

theorem pulses_of_mem (ht : Tests P D)
    (hm : ∀ p : Letter P, Inside D p.2.val → ∀ t, S.pulse p t ∈ M) :
    Pulses J M D := by
  refine Pulses.of_approximation S.regular ht ?_
  intro i f hf
  exact S.weak (i, ⟨f,hf.1⟩) (hm _ hf.2)

theorem pulses (ht : Tests P D) : Pulses J (S.algebra D) D :=
  S.pulses_of_mem ht fun _ hp => S.pulse_mem hp

theorem external (hl : J.IsLocal) (hv : V ⊆ exterior D) (ht : Tests P V) :
    Pulses J (S.algebra D).commutant V :=
  S.pulses_of_mem ht fun _ hp => S.exterior_mem hl hv hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.System
end
