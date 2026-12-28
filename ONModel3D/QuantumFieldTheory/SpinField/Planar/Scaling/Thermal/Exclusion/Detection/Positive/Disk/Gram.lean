module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Resample

/-! The plane scalar product of product vectors factors through a
single positive exterior kernel. Inserting an arbitrary signed
rank-one kernel against these vectors fixes its vacuum leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Positive.Opposite (reverse)
open Wall (predict)

private theorem pull (X : Observable) :
    (∫ σ, X σ ∂vacuum) = ∫ σ, predict (square h) X σ ∂vacuum := by
  simpa only [mul_one] using Wall.pull (A := square h) X (H := fun _ => 1)
    measurable_const (fun _ _ _ => rfl) (integrable_const _)

theorem gram (hh : 1 ≤ h) (U V : Exterior h) (f g p q : Test (Patch h)) :
    ⟪project0 (U.val * element f g),project0 (V.val * element p q)⟫_ℝ =
      ⟪lift g,lift q⟫_ℝ * ∫ σ, ((U.val * V.val) * element f p) σ ∂vacuum := by
  have hd (W : Exterior h) (a b : Test (Patch h)) :
      DependsOn (reverse (W.val * element a b)) (Stiffness.Markov.lower 2 0) := by
    intro σ τ e
    exact congrArg₂ (· * ·) (exterior_before W e) (before a b e)
  rw [folded (hd U f g) (hd V p q)]
  change (∫ σ, ((U.val * element f g) * reverse (V.val * element p q)) σ ∂vacuum) = _
  rw [pull (h := h),resample hh,pull (h := h) ((U.val * V.val) * element f p)]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]

def coupling (U V : Exterior h) := ∫ σ, ((U.val * V.val) * weight h) σ ∂vacuum

theorem products (hh : 1 ≤ h) (U V : Exterior h) (f g : Test (Patch h)) :
    ⟪project0 (vector U f),project0 (vector V g)⟫_ℝ =
      ⟪lift f,lift g⟫_ℝ * coupling U V :=
  gram hh U V 1 f 1 g

theorem matrix (hh : 1 ≤ h) (U : Exterior h) (g p q : Test (Patch h)) :
    ⟪project0 (vector U g),project0 (element p q)⟫_ℝ =
      ⟪lift g,lift q⟫_ℝ * ⟪origin,project0 (vector U p)⟫_ℝ := by
  have h₁ : (unit h).val = 1 := rfl
  simpa only [h₁,one_mul,mul_one,left_origin,vector] using gram hh U (unit h) 1 g p q

private theorem strict {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {f : A → ℝ} (hp : ∀ x, 0 < f x) (hi : Integrable f μ) :
    0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi,
    show support f = Set.univ from Set.eq_univ_of_forall (fun x => (hp x).ne'),measure_univ]
  exact one_pos

theorem weight_pos (h : ℕ) (σ : SpinConfiguration 2) : 0 < weight h σ := by
  change 0 < (1:ℝ) * ⟪lift (1 : Test (Patch h)),lift (Square.column h σ)⟫_ℝ / bottom h σ
  rw [one_mul,inner_lift]
  refine div_pos ?_ (amplitude_positive (cube h) (energy_pos h) (project h σ))
  simp only [ContinuousMap.one_apply,one_mul]
  exact strict (Square.column_pos h σ)
    ((Square.column h σ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem reference (h : ℕ) : ∃ U : Exterior h, coupling U U = 1 := by
  let c := ∫ σ, weight h σ ∂vacuum
  have hc : 0 < c := strict (weight_pos h) (Wall.integrable _)
  let U : Exterior h := ⟨ContinuousMap.const _ (Real.sqrt c)⁻¹,fun _ _ _ => rfl⟩
  refine ⟨U,?_⟩
  change (∫ σ, (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * weight h σ ∂vacuum) = 1
  rw [integral_const_mul,← sq,inv_pow,Real.sq_sqrt hc.le]
  exact inv_mul_cancel₀ hc.ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
