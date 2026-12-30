module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The limiting reading of one root is covariant under every orthogonal map:
the frame, the strain and the outer points move together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight affine)
open Stress.Shear.Net.Law.Limit (Key Data color tests vector project Joint)
open scoped Topology

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) {M : ℝ} (t : Spacing)
variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C ρ : ℝ} {n : ℕ}
variable {O : Stress.Tensor} {g₀ : SpinGroup 3}

/-- The common layout of the reports in units of their distance. -/
def layout (M : ℝ) (ω : Grid.Net.Public H) : Grid.Table (Grid.Net.Index k M) :=
  Grid.Net.table W (XY.freeState NonGaussian.betaChi) H k 1 M ω

theorem layout_included (ω : Grid.Net.Public H) (m : ℕ) (i : Fin m → Grid.Net.Index k M) :
    Grid.Included (layout W H k M (act H g₀ ω)) M m i ↔ Grid.Included (layout W H k M ω) M m i := by
  have h (a b : Grid.Net.Index k M) :
      Critical.Interaction.radius ((layout W H k M (act H g₀ ω)).pos a -
        (layout W H k M (act H g₀ ω)).pos b) =
      Critical.Interaction.radius ((layout W H k M ω).pos a - (layout W H k M ω).pos b) := by
    change Critical.Interaction.radius (Grid.turn (g₀ * ω.2.1) _ - Grid.turn (g₀ * ω.2.1) _) =
      Critical.Interaction.radius (Grid.turn ω.2.1 _ - Grid.turn ω.2.1 _)
    rw [← Grid.turn_sub,← Grid.turn_sub,Stress.Geometry.interaction_radius,
      Stress.Geometry.interaction_radius,Grid.turn_radius,Grid.turn_radius]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun b => by
    rw [h]))

theorem layout_weight (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x)
    (A : Stress.Tensor) (ω : Grid.Net.Public H) (m : ℕ) (i : Fin m → Grid.Net.Index k M)
    (b : Fin m → Chain.Label) :
    affine A (layout W H k M ω) m i b = ∑ d : Fin m → Chain.Label, (∏ j, label O (d j) (b j)) *
      affine (O * A * Oᵀ) (layout W H k M (act H g₀ ω)) m i d := by
  have hp : (layout W H k M (act H g₀ ω)).pos ∘ i =
      fun j => O *ᵥ ((layout W H k M ω).pos ∘ i) j := by
    funext j
    rw [← h₀]
    exact Grid.turn_mul g₀ ω.2.1 _
  simp only [affine]
  rw [hp]
  exact weight_orthogonal hO m A _ b

theorem placed (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M) (hρ : 0 < ρ) (hsize : 204 * t.val * M ≤ ρ)
    (ω : Grid.Net.Public H) (u : ℝ) {y : Config 2 n} (hy : Apart (2*ρ) y) :
    Placed ρ (tests W H k hk M 3 t ω blank u 0) y := by
  have hF (i) (x : Point 2) (hx : x ∈ tsupport ⇑(tests W H k hk M 3 t ω blank u 0 i)) :
      ‖x‖ ≤ ρ := by
    refine (tests_support W H k hk t ω hM _ i x hx).trans ?_
    have : 0 ≤ t.val * M := mul_nonneg t.property.le (by linarith)
    linarith
  refine ⟨fun i => (isCompact_closedBall (0 : Point 2) ρ).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ?_,fun i j hij => ?_,fun i j x hx => ?_,fun i j hij => ?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact hF i x hx
  · by_contra hne
    have := hy.2 i j hne
    rw [hij,sub_self,norm_zero] at this
    linarith
  · have h₁ := hy.1 j
    have h₂ := norm_sub_norm_le (y j) x
    rw [norm_sub_rev] at h₂
    linarith [hF i x hx]
  · linarith [hy.2 i j hij]

theorem placed_turn (hk : 1 ≤ (k:ℝ)) (hM : 1 ≤ M) (hρ : 0 < ρ) (hsize : 204 * t.val * M ≤ ρ)
    (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (ω : Grid.Net.Public H) (u : ℝ)
    {y : Config 2 n} (hy : Apart (2*ρ) y) :
    Placed ρ (fun i => turned O hO (tests W H k hk M 3 t ω blank u 0 i)) y := by
  have hF (i) (x : Point 2)
      (hx : x ∈ tsupport ⇑(turned O hO (tests W H k hk M 3 t ω blank u 0 i))) : ‖x‖ ≤ 2*ρ := by
    have h₁ : (move O hO).symm x ∈ tsupport ⇑(tests W H k hk M 3 t ω blank u 0 i) :=
      tsupport_comp_subset_preimage _ (move O hO).symm.continuous hx
    have h₂ := tests_support W H k hk t ω hM _ i _ h₁
    have h₃ := Grid.turn_le g₀ ((move O hO).symm x)
    rw [h₀,← move_apply hO,(move O hO).apply_symm_apply] at h₃
    have : 0 ≤ t.val * M := mul_nonneg t.property.le (by linarith)
    linarith
  refine ⟨fun i => (isCompact_closedBall (0 : Point 2) (2*ρ)).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ?_,(placed W H k t hk hM hρ hsize ω u hy).distinct,
    fun i j x hx => ?_,(placed W H k t hk hM hρ hsize ω u hy).apart⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact hF i x hx
  · have h₁ := hy.1 j
    have h₂ := norm_sub_norm_le (y j) x
    rw [norm_sub_rev] at h₂
    linarith [hF i x hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
