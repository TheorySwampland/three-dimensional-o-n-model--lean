module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeDrift
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus

/-! The Ward identity of the limiting moments. The lattice flux of the sampled angles
converges to the current field of the gradient, and the variation of each field is
replaced by its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

variable (hβ : 0 < β) (hν : IsPhase β ν) (hJ : HasCurrentMoments β ν T) (hT : T.adjoint = -T)
  (y : SpinSpace N)

include hν hT in
/-- The Ward identity at one scale. -/
theorem integral_slope_mul (r : Scale) {g : RealTest} (hg : HasCompactSupport (⇑g)) {ι : Type}
    [DecidableEq ι] (s : Finset ι) (v : ι → Test) (hv : ∀ i, Compact (v i)) :
    (∫ σ, currentField β T r (slope r g) σ *
      ∏ i ∈ s, jointField β T (magnetization ν) y r (v i) σ ∂ν.toMeasure) =
        ∫ σ, ∑ i ∈ s, drift β T y r g (v i) σ *
          ∏ j ∈ s.erase i, jointField β T (magnetization ν) y r (v j) σ ∂ν.toMeasure := by
  have hF : Continuous fun σ => ∏ i ∈ s, jointField β T (magnetization ν) y r (v i) σ :=
    continuous_finsetProd _ fun i _ => continuous_jointField _ y r (v i)
  have hG : Continuous fun σ => ∑ i ∈ s, drift β T y r g (v i) σ *
      ∏ j ∈ s.erase i, jointField β T (magnetization ν) y r (v j) σ :=
    continuous_finsetSum _ fun i _ => (continuous_drift y r g (hv i)).mul
      (continuous_finsetProd _ fun j _ => continuous_jointField _ y r (v j))
  have h := Ward.flux_identity hν.gibbs hT (angle r g hg) hF hG fun t σ => ?_
  · simp only [flux_angle, neg_mul] at h
    rw [integral_neg, neg_inj] at h
    exact h
  · refine (HasDerivAt.fun_finsetProd fun i _ =>
      hasDerivAt_jointField hT (magnetization ν) y r g hg (hv i) σ t).congr_deriv ?_
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem jointField_cur (v y : SpinSpace N) (r : Scale) (u : Fin 3 → RealTest)
    (σ : SpinConfiguration N) : jointField β T v y r (cur u) σ = currentField β T r u σ := by
  rw [jointField, spinField, cur_none, map_zero, map_zero, add_zero]
  rfl

variable (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

include hT in
/-- The Ward identity of the limiting moments. -/
theorem mean_ward {g : RealTest} (hg : HasCompactSupport (⇑g)) {ι : Type} [DecidableEq ι]
    (s : Finset ι) (v : ι → Test) (hv : ∀ i, Compact (v i)) :
    mean U hU (fieldMap hβ hν hJ y (cur (grad g)) * ∏ i ∈ s, fieldMap hβ hν hJ y (v i)) =
      ∑ i ∈ s, variation (Ward.contact β ν T T 0) ⟪y, T (magnetization ν)⟫_ℝ g (v i) *
        mean U hU (∏ j ∈ s.erase i, fieldMap hβ hν hJ y (v j)) := by
  set m := magnetization ν
  let F : tempered ν := ∏ i ∈ s, fieldMap hβ hν hJ y (v i)
  let P (i : ι) : tempered ν := ∏ j ∈ s.erase i, fieldMap hβ hν hJ y (v j)
  let b (i : ι) : ℝ := variation (Ward.contact β ν T T 0) ⟪y, T m⟫_ℝ g (v i)
  let A : Family N := fun r => ⟨jointField β T m y r (cur (grad g - slope r g)),
    continuous_jointField _ y r _⟩
  let D (i : ι) : Family N := fun r => ⟨fun σ => drift β T y r g (v i) σ - b i,
    (continuous_drift y r g (hv i)).sub continuous_const⟩
  have hF (r : Scale) (σ : SpinConfiguration N) :
      F.val r σ = ∏ i ∈ s, jointField β T m y r (v i) σ := prod_apply _ _ r σ
  have hP (i : ι) (r : Scale) (σ : SpinConfiguration N) :
      (P i).val r σ = ∏ j ∈ s.erase i, jointField β T m y r (v j) σ := prod_apply _ _ r σ
  have hA : IsNull ν A := by
    refine tendsto_joint_sq hβ hν hT y (w := fun r => cur (grad g - slope r g)) (fun r a => ?_)
      fun a => ?_
    · cases a with
      | none => exact HasCompactSupport.zero
      | some i =>
        exact HasCompactSupport.sub (compact_axisDerivative i hg) (compact_slope r hg i)
    · cases a with
      | none =>
        simp only [cur_none, map_zero]
        exact tendsto_const_nhds
      | some i =>
        refine (tendsto_slope_norm g i).congr fun r => ?_
        exact map_sub_rev _ _ _
  have h1 := (hA.tendsto_mul F.property).mono_left hU
  have h2 (i : ι) := (IsNull.tendsto_mul (A := D i) (tendsto_drift hβ hν y g (hv i))
    (P i).property).mono_left hU
  have h3 := h1.add (tendsto_finsetSum s fun i _ =>
    (h2 i).add ((tendsto_mean U hU (P i)).const_mul (b i)))
  simp only [zero_add] at h3
  refine mean_eq U hU (h3.congr fun r => ?_)
  have h4 := integral_slope_mul hν hT y r hg s v hv
  have hi (i : ι) : Integrable (fun σ => drift β T y r g (v i) σ * (P i).val r σ) ν.toMeasure :=
    Twist.integrable ((continuous_drift y r g (hv i)).mul ((P i).val r).continuous)
  have h5 (i : ι) : (∫ σ, D i r σ * (P i).val r σ ∂ν.toMeasure) +
      b i * ∫ σ, (P i).val r σ ∂ν.toMeasure =
        ∫ σ, drift β T y r g (v i) σ * (P i).val r σ ∂ν.toMeasure := by
    rw [← integral_const_mul, ← integral_add
      (Ward.integrable_product (D i r).continuous ((P i).val r).continuous)
      ((integrable_map ((P i).val r)).const_mul (b i))]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change (drift β T y r g (v i) σ - b i) * _ + b i * _ = _
    ring
  have h6 : (∫ σ, ∑ i ∈ s, drift β T y r g (v i) σ * (P i).val r σ ∂ν.toMeasure) =
      ∫ σ, currentField β T r (slope r g) σ * F.val r σ ∂ν.toMeasure := by
    simp only [hP, hF]
    exact h4.symm
  simp only [h5]
  rw [← integral_finsetSum _ fun i _ => hi i, h6, ← integral_add
    (Ward.integrable_product (A r).continuous (F.val r).continuous)
    (Ward.integrable_product (continuous_currentField r _) (F.val r).continuous)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change jointField β T m y r (cur (grad g - slope r g)) σ * F.val r σ + _ =
    jointField β T m y r (cur (grad g)) σ * F.val r σ
  rw [jointField_cur, jointField_cur, ← add_mul, ← currentLinear_apply, ← currentLinear_apply,
    ← currentLinear_apply, ← map_add, sub_add_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
