module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient.Grid.Same

/-! # A common limit for the corrected mass

Rounding at a fixed direction gives admissible marks on each mesh.
The grid lemma then uses the tail bound to remove its clipping level.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose.Forest (thermal)
open scoped Topology

open Dose.Forest (mass)
variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {n : ℕ}

theorem grid_marks (hu : ∀ i, 0 < u i) (htu : Tendsto u atTop atTop)
    (Y : Config 2 n) (j : Fin n → Fin 3) :
    marks u hu (fun i => Grid.bonds hu i j Y) Y j := by
  let a i := reciprocal (u i) (hu i)
  have ha : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp htu)
  have ht := NonGaussian.Ratio.tendsto_atBot_of_vanishing ha
  exact ⟨fun _ _ => rfl,tendsto_pi_nhds.mpr fun i =>
    (Collision.tendsto_rounded (Y i)).comp ht⟩

theorem same (hs : Separated ν S p u hu v hv) (htu : Tendsto u atTop atTop)
    (htv : Tendsto v atTop atTop) (M : ℕ) {k : ℕ} {X : Config 2 (k+k)}
    (hi : Function.Injective X) (hx : ∀ i, ‖X i‖ < 1) (n : ℕ)
    (ha : ∀ ε > 0, ∃ L > 0, ∀ᶠ i in atTop,
      mass (M+1) (u i) (fun x : Fin n → LatticeBond =>
        max 0 (|kernel ν S p M (u i) (hu i) X x|-L)) ≤ ε)
    (hb : ∀ ε > 0, ∃ L > 0, ∀ᶠ i in atTop,
      mass (M+1) (v i) (fun x : Fin n → LatticeBond =>
        max 0 (|kernel ν S p M (v i) (hv i) X x|-L)) ≤ ε) :
    ∃ c : ℝ,
      Tendsto (fun i => mass (M+1) (u i)
        (fun x : Fin n → LatticeBond => kernel ν S p M (u i) (hu i) X x)) atTop (𝓝 c) ∧
      Tendsto (fun i => mass (M+1) (v i)
        (fun x : Fin n → LatticeBond => kernel ν S p M (v i) (hv i) X x)) atTop (𝓝 c) := by
  refine Grid.same (M := M) (X := X) hu hv htu htv
    (fun i => kernel ν S p M (u i) (hu i) X) (fun i => kernel ν S p M (v i) (hv i) X)
    ha hb fun Y hY hd hy _ j => ?_
  obtain ⟨c,h₁,h₂⟩ := Partition.same hs M hi hx hY hd hy j
  exact ⟨c,h₁ _ (grid_marks hu htu Y j),h₂ _ (grid_marks hv htv Y j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Coefficient
end
