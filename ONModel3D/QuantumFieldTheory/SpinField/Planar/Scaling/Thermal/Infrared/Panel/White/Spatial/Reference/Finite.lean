module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-! A comparison with a translated free box at the original
temperature. Its constant is uniform over every larger volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost Family moved_inside cube_disjoint heatedPinning)
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)
open scoped Topology

variable {o : Site} {r : ℕ} {M : ℝ} {Λ : Finset Site}

private theorem switch_exterior (b : Length.Band) {F : SpinConfiguration 2 → ℝ}
    (hf : Continuous F) (hl : DependsOn F (Λ : Set Site)) (σ τ : SpinConfiguration 2) :
    (∫ ω, F ω ∂(volumeLaw b Λ 0 σ).toMeasure) =
      ∫ ω, F ω ∂(volumeLaw b Λ 0 τ).toMeasure := by
  let X : C(SpinConfiguration 2, ℝ) := ⟨F, hf⟩
  refine (integral_volumeLaw b Λ 0 σ X).trans
    (Eq.trans ?_ (integral_volumeLaw b Λ 0 τ X).symm)
  apply congrArg (finiteExpectation _ _ _)
  funext y
  apply hl
  intro x hx
  simp [fillRegion, show x ∈ Λ from hx]

theorem finite_box (b : Length.Band) (hr : 1 ≤ r) (hM : 0 < M)
    (hc : Cost b (box (4 * r)) (box r) (cubeWall (4 * r)) M)
    (h : move o (box (4 * r)) ⊆ Λ) (σ : SpinConfiguration 2) :
    Dominates (volumeLaw b Λ 0 σ) (XY.freeLaw b (move o (box (4 * r))))
      (move o (box r)) M := by
  intro F hf hp hl
  have he : move o (box r) ⊆ move o (box (4 * r)) :=
    Equator.Window.Prediction.move_inside (by rw [Equator.Window.Prediction.gap_self]; omega)
  have H : Family Λ (fun _ : Unit => move o (box (4 * r))) (fun _ => move o (box r))
      (fun _ => move o (cubeWall (4 * r))) :=
    ⟨fun _ => h, fun _ _ hn => (hn (Subsingleton.elim _ _)).elim, fun _ => he,
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (moved_inside _ (by omega))⟩
  have ho : o ∈ Λ := h (Equator.Window.Prediction.gap_le.mp ((Equator.Window.Prediction.gap_self _).le.trans (Nat.zero_le _)))
  have ht := H.estimate (Length.in_band b.property).1.le ⟨o, ho⟩ (C := fun _ => M) (fun _ => hM)
    (fun _ => hc.move_by o) (F := fun _ => F) (fun _ => hf) (fun _ => hp) (fun _ => hl)
  simp only [Fintype.prod_unique] at ht
  rw [switch_exterior b hf (hl.mono (Finset.coe_subset.mpr (he.trans h))) σ (exterior 0),
    XY.freeLaw, switch_exterior b hf (hl.mono (Finset.coe_subset.mpr he)) XY.aligned (exterior 0)]
  exact ht

theorem dominates_box (b : Length.Band) (hr : 1 ≤ r) (hM : 0 < M)
    (hc : Cost b (box (4 * r)) (box r) (cubeWall (4 * r)) M) :
    Dominates (XY.freeState b) (XY.freeLaw b (move o (box (4*r)))) (move o (box r)) M := by
  intro F hf hp hl
  have ht := XY.tendsto_freeLaw (Length.in_band b.property).1.le eventually_subset_box
  have hi := ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨F,hf⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht
  refine le_of_tendsto hi ?_
  filter_upwards [eventually_subset_box (move o (box (4 * r)))] with n hn
  exact finite_box b hr hM hc hn XY.aligned F hf hp hl

theorem domination (ht : Current.BoundedTwist) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (b : Length.Band) (o : Site) (n : ℕ), 1 ≤ n →
      Dominates (XY.freeState b) (reference b n o) (move o (box (32*n))) M := by
  obtain ⟨M,hM,h⟩ := heatedPinning ht
  refine ⟨max 1 M,le_max_left _ _,fun b o n hn => ?_⟩
  have hh := Length.in_band b.property
  have h₁ : 1 ≤ 32*n := by omega
  unfold reference
  rw [show 128*n = 4*(32*n) by omega]
  exact (dominates_box b h₁ hM (h b hh.1.le hh.2 _ h₁).1).weaken (le_max_right 1 M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference
