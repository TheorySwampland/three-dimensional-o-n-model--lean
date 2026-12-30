module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote
import Mathlib.Tactic.Linarith

/-! Uniformly discard distant conditional records once the mesh is
fine and the product of mass and observation radius is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Length (Band)
open StatisticalMechanics Finset
open Planar.Stress.Fixed.Gap.Report (Test)
open Recovery.Cell (information)
open Equator.Arm.Opening.Guard (Flat)
open Equator.Arm.Opening.Guard.Corner (cube_le)
open scoped Topology


theorem eventually_prediction (hc : Guard.Corner) {ι : Type*} {l : Filter ι}
    {b : ι → Band} {r : ι → ℕ} (hr : Tendsto r l atTop)
    (hm : Tendsto (fun i => (r i:ℝ) * Thermal.m (b i)) l (𝓝 0))
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N ≤ M ∧ ∀ᶠ i in l, ∀ (o : Site) (J P : Finset Site) (Q : Set Site),
      Flat J → P ⊆ move o (box (N*r i)) → Disjoint Q (move o (box (M*r i)) : Set Site) →
      ∀ F : SpinConfiguration 2 → ℝ, Test F 1 → DependsOn F (P : Set Site) →
        (∫ σ, ((XY.freeState (b i)).toMeasure[F | information ((J : Set Site) ∪ Q)] σ -
          (XY.freeState (b i)).toMeasure[F | information (J : Set Site)] σ)^2
          ∂(XY.freeState (b i)).toMeasure) ≤ ε := by
  obtain ⟨m,d,hd,hc⟩ := hc (ε/2) (half_pos hε)
  let M := max N (m*N)
  have ht : Tendsto (fun i => N * r i) l atTop := hr.const_mul_atTop' (show 0 < N from hN)
  have he : Tendsto (fun i => ((N * r i : ℕ) : ℝ) * Thermal.m (b i)) l (𝓝 0) := by
    simpa only [Nat.cast_mul, mul_assoc, mul_zero] using hm.const_mul (N:ℝ)
  refine ⟨M, le_max_left _ _, ?_⟩
  filter_upwards [ht.eventually hc, he.eventually_le_const hd] with i hi hdi o J P Q hJ hP hQ F hF hdep
  apply Recovery.Plane.Remote.infinite_of_finite hF
  intro A hA
  have hAF : Disjoint A (move o (box (M*r i))) :=
    Finset.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp hQ (hA ha) hb
  have hPin : P ⊆ move o (box (M*r i)) :=
    hP.trans (cube_le (Nat.mul_le_mul_right _ (le_max_left _ _)))
  refine (finite_gap (b i) (hAF.mono_right hPin).symm hF hdep).trans ?_
  have hfar : Disjoint A (move o (box (m * (N * r i)))) :=
    hAF.mono_right (cube_le (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right _ _)))
  linarith only [hi (b i) hdi o J P A hJ hP hfar]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Remote
end
