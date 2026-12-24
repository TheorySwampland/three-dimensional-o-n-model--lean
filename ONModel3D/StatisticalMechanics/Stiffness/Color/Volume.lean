module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Joint
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Average
public import ONModel3D.StatisticalMechanics.ExternalField.Upper.Law
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic
import Mathlib.Tactic.Ring

/-! A finite region with arbitrary exterior vectors in a homogeneous field as a
finite graph with field vectors. The box kernels of two unit axes have the same
mean in every Gibbs state of the field, since both count the open paths of the
region, continuity/scalar-variance/transport.md, section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open Directional (adjacent)
open ExternalField (IsFieldGibbs fieldExpectation fieldResample)
open LeeYang (mean)
open scoped InnerProductSpace

variable {N : ℕ+} {β H : ℝ} {e : Spin N} {Λ : Finset Site} {p q : SpinSpace N} {x y : Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The coordinates of a configuration along a vector. -/
def coordinate (p : SpinSpace N) (σ : SpinConfiguration N) (x : Site) : ℝ := ⟪p, (σ x).val⟫_ℝ

theorem continuous_coordinate (p : SpinSpace N) : Continuous (coordinate (N := N) p) :=
  continuous_pi fun x => continuous_const.inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp (continuous_apply x))

/-- The field vectors at the inner sites. -/
def boundary (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N) (i : ↥Λ) :
    SpinSpace N := H • e.val + ∑ y ∈ adjacent i.val \ Λ, β • b y

theorem inner_boundary (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N)
    (v : SpinSpace N) (i : ↥Λ) : ⟪v, boundary β e H Λ b i⟫_ℝ =
      H * ⟪e.val, v⟫_ℝ + ∑ y ∈ adjacent i.val \ Λ, β * ⟪v, b y⟫_ℝ := by
  rw [boundary, inner_add_right, real_inner_smul_right, inner_sum, real_inner_comm v]
  simp only [real_inner_smul_right]

/-- The exponent of the region is the exponent of the graph. -/
theorem fieldEnergy_weight (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (b : Site → SpinSpace N) (η : Pattern N Λ) :
    Real.exp (ExternalField.Upper.fieldEnergy e H Λ η) * weight β Λ b η =
      Real.exp (Mark.spinAction (inner β Λ) (boundary β e H Λ b) η) := by
  let u : Site → SpinSpace N := fun x => if hx : x ∈ Λ then (η ⟨x, hx⟩).val else b x
  have hu (i : ↥Λ) : u i.val = (η i).val := dite_eq_left i.property
  have ho (y : Site) (h : y ∉ Λ) : u y = b y := dite_eq_right h
  have h1 := sum_incident Λ (g := fun x y => β * ⟪u x, u y⟫_ℝ) fun x y => by rw [real_inner_comm]
  have h2 : β * ∑ e ∈ incidentBonds Λ, ⟪u e.1, u (e.1 + Pi.single e.2 1)⟫_ℝ =
      ∑ e ∈ incidentBonds Λ, β * ⟪u e.1, u (target e)⟫_ℝ := Finset.mul_sum _ _ _
  have h3 (x : Site) : ∑ y : ↥Λ, coupling β x y.val * ⟪u x, u y.val⟫_ℝ =
      ∑ y ∈ adjacent x with y ∈ Λ, β * ⟪u x, u y⟫_ℝ := by
    rw [sum_coupling β Λ x fun y => ⟪u x, u y⟫_ℝ, Finset.mul_sum]
  refine (Real.exp_add _ _).symm.trans (congrArg Real.exp ?_)
  change H * ∑ i, ⟪e.val, (η i).val⟫_ℝ + β * ∑ e ∈ incidentBonds Λ,
    ⟪u e.1, u (e.1 + Pi.single e.2 1)⟫_ℝ = (∑ i : ↥Λ, ∑ j : ↥Λ,
      coupling β i.val j.val * ⟪(η i).val, (η j).val⟫_ℝ) / 2 +
        ∑ i : ↥Λ, ⟪boundary β e H Λ b i, (η i).val⟫_ℝ
  simp only [← hu]
  rw [h2, h1]
  simp only [h3]
  rw [Finset.sum_coe_sort Λ fun x => ∑ y ∈ adjacent x with y ∈ Λ, β * ⟪u x, u y⟫_ℝ, add_left_comm]
  refine congrArg _ ?_
  rw [← Finset.sum_coe_sort Λ fun x => ∑ y ∈ adjacent x \ Λ, β * ⟪u x, u y⟫_ℝ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (u i.val) (boundary β e H Λ b i), inner_boundary]
  refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
  rw [ho y (Finset.mem_sdiff.mp hy).2]

theorem fieldExpectation_eq (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site)
    (b : Site → SpinSpace N) (F : Pattern N Λ → ℝ) : fieldExpectation β e H Λ b F =
      mean (Mark.spinAction (inner β Λ) (boundary β e H Λ b)) F := by
  rw [ExternalField.Upper.fieldExpectation_quotient]
  simp only [fieldEnergy_weight]
  rfl

/-- The box kernel at the actual coordinates of a configuration. -/
def axisBox (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site) (p : SpinSpace N) (x y : Site)
    (σ : SpinConfiguration N) : ℝ := boxKernel β (H * ⟪e.val, p⟫_ℝ) Λ (coordinate p σ) x y

theorem continuous_axisBox (β : ℝ) (e : Spin N) (H : ℝ) (Λ : Finset Site) (p : SpinSpace N)
    (x y : Site) : Continuous (axisBox β e H Λ p x y) :=
  (continuous_boxKernel β Λ x y).comp (continuous_const.prodMk (continuous_coordinate p))

theorem axisBox_fill (hx : x ∈ Λ) (hy : y ∈ Λ) (β : ℝ) (e : Spin N) (H : ℝ) (p : SpinSpace N)
    (σ : SpinConfiguration N) (η : Pattern N Λ) : axisBox β e H Λ p x y (fillRegion Λ σ η) =
      Mark.axisKernel (inner β Λ) (boundary β e H Λ fun z => (σ z).val) p ⟨x, hx⟩ ⟨y, hy⟩ η := by
  rw [axisBox, boxKernel_in β _ _ hx hy, Mark.axisKernel]
  have h1 : outer β (H * ⟪e.val, p⟫_ℝ) Λ (coordinate p (fillRegion Λ σ η)) =
      Mark.along p (boundary β e H Λ fun z => (σ z).val) := by
    funext i
    rw [Mark.along, inner_boundary]
    refine congrArg _ (Finset.sum_congr rfl fun z hz => ?_)
    rw [coordinate, fillRegion, dite_eq_right (Finset.mem_sdiff.mp hz).2]
  have h2 : within Λ (coordinate p (fillRegion Λ σ η)) = Mark.along p (Mark.vectors η) := by
    funext i
    rw [within, coordinate, fillRegion, dite_eq_left i.property]
    rfl
  rw [h1, h2]

/-- The mean of the box kernel does not depend on the axis. -/
theorem integral_axisBox (hN : 2 ≤ N.val) (hν : IsFieldGibbs β e H ν) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (Λ : Finset Site) (x y : Site) :
    ∫ σ, axisBox β e H Λ p x y σ ∂ν.toMeasure = ∫ σ, axisBox β e H Λ q x y σ ∂ν.toMeasure := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · have h1 (p : SpinSpace N) (hp : ‖p‖ = 1) := ExternalField.isFieldGibbs_iff.mp hν Λ
      ⟨_, continuous_axisBox β e H Λ p x y⟩
    refine (h1 p hp).trans (Eq.trans ?_ (h1 q hq).symm)
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    change fieldExpectation β e H Λ _ _ = fieldExpectation β e H Λ _ _
    rw [fieldExpectation_eq, fieldExpectation_eq]
    simp only [ContinuousMap.coe_mk, axisBox_fill h.1 h.2]
    exact (Mark.mean_axisKernel_open hN hp _ _).trans (Mark.mean_axisKernel_open hN hq _ _).symm
  · simp only [axisBox, boxKernel_out β _ _ h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
