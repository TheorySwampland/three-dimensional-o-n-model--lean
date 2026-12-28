module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! One-sided comparison on a translated cube for arbitrary finite
free ambient volumes and for the full lattice. The extension of the
finite configuration does not enter the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost Family moved_inside cube_disjoint)
open scoped Topology

variable {μ η : ProbabilityMeasure (SpinConfiguration 2)} {o : Site}
  {r : ℕ} {M : ℝ} {V Λ : Finset Site}

def Dominates (η μ : ProbabilityMeasure (SpinConfiguration 2)) (V : Finset Site) (M : ℝ) : Prop :=
  ∀ F : SpinConfiguration 2 → ℝ, Continuous F → (∀ σ, 0 ≤ F σ) → DependsOn F (V : Set Site) →
    (∫ σ, F σ ∂η.toMeasure) ≤ M * ∫ σ, F σ ∂μ.toMeasure

private theorem switch_exterior {F : SpinConfiguration 2 → ℝ}
    (hf : Continuous F) (hl : DependsOn F (Λ : Set Site)) (σ τ : SpinConfiguration 2) :
    (∫ ω, F ω ∂(volumeLaw betaChi Λ 0 σ).toMeasure) =
      ∫ ω, F ω ∂(volumeLaw betaChi Λ 0 τ).toMeasure := by
  let X : C(SpinConfiguration 2, ℝ) := ⟨F, hf⟩
  refine (integral_volumeLaw betaChi Λ 0 σ X).trans
    (Eq.trans ?_ (integral_volumeLaw betaChi Λ 0 τ X).symm)
  apply congrArg (finiteExpectation _ _ _)
  funext y
  apply hl
  intro x hx
  simp [fillRegion, show x ∈ Λ from hx]

private theorem finite_box (hr : 1 ≤ r) (hM : 0 < M)
    (hc : Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) M)
    (h : move o (box (4 * r)) ⊆ Λ) (σ : SpinConfiguration 2) :
    Dominates (volumeLaw betaChi Λ 0 σ) (XY.freeLaw betaChi (move o (box (4 * r))))
      (move o (box r)) M := by
  intro F hf hp hl
  have he : move o (box r) ⊆ move o (box (4 * r)) :=
    Prediction.move_inside (by rw [Prediction.gap_self]; omega)
  have H : Family Λ (fun _ : Unit => move o (box (4 * r))) (fun _ => move o (box r))
      (fun _ => move o (cubeWall (4 * r))) :=
    ⟨fun _ => h, fun _ _ hn => (hn (Subsingleton.elim _ _)).elim, fun _ => he,
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (moved_inside _ (by omega))⟩
  have ho : o ∈ Λ := h (Prediction.gap_le.mp ((Prediction.gap_self _).le.trans (Nat.zero_le _)))
  have ht := H.estimate betaChi_pos.le ⟨o, ho⟩ (C := fun _ => M) (fun _ => hM)
    (fun _ => hc.move_by o) (F := fun _ => F) (fun _ => hf) (fun _ => hp) (fun _ => hl)
  simp only [Fintype.prod_unique] at ht
  rw [switch_exterior hf (hl.mono (Finset.coe_subset.mpr (he.trans h))) σ (exterior 0),
    XY.freeLaw, switch_exterior hf (hl.mono (Finset.coe_subset.mpr he)) XY.aligned (exterior 0)]
  exact ht

theorem dominates_box (hr : 1 ≤ r) (hM : 0 < M)
    (hc : Cost betaChi (box (4 * r)) (box r) (cubeWall (4 * r)) M)
    (he : FreeExterior η (move o (box (4 * r)))) :
    Dominates η (XY.freeLaw betaChi (move o (box (4 * r)))) (move o (box r)) M := by
  rcases he with hη | ⟨Λ, σ, hΛ, rfl⟩
  · intro F hf hp hl
    have ht := (isFreeBoundaryState_iff_tendsto betaChi η (fun _ => XY.aligned)).mp hη
    have hi := ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F, hf⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp ht
    refine le_of_tendsto hi ?_
    filter_upwards [eventually_subset_box (move o (box (4 * r)))] with n hn
    exact finite_box hr hM hc hn XY.aligned F hf hp hl
  exact finite_box hr hM hc hΛ σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
