module

public import ONModel3D.StatisticalMechanics.Cylinder.Cyclic.Grid
public import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Heat
public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Weighted
import Mathlib.Tactic

/-! Limits of finite skew traces and periodic weighted sums along the same grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic

open Finset MeasureTheory Filter
open scoped Topology Matrix

open PhaseDiagram

theorem heat_limit (N L : ℕ+) (β : ℝ) (p : ℕ) [NeZero (2*p)] :
    Tendsto (fun n => (Diagonal.D L β (point N n) (weight N n) ^ p).trace)
      atTop (𝓝 (heat N L β p)) := by
  rw [heat_eq]
  simp_rw [Diagonal.trace_D_flat]
  exact grid_limit N _ (continuous_heat N L β p)

theorem test_limit (N L : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L.val)
    (F : (Diagonal.Site L → Spin N) → ℝ) (hF : Continuous F) :
    Tendsto (fun n => Diagonal.total β (point N n) (weight N n) F)
      atTop (𝓝 ((∫ σ, F σ ∂Periodic.law N L β L.val) * Spectral.partition N L β L.val)) := by
  have hp := (Periodic.partition_pos N L hβ hL).ne'
  rw [Periodic.partition N L hβ hL] at hp ⊢
  rw [Periodic.law, integral_torusLaw, div_mul_cancel₀ _ hp]
  refine (grid_limit N _ (hF.mul (continuous_torusWeight N β
    (FixedCenter.Large.prismMap L.val L.val)))).congr fun n => ?_
  refine sum_congr rfl fun σ _ => ?_
  dsimp
  ring

theorem total_limit (N L : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (hL : 2 ≤ L.val) :
    Tendsto (fun n => Diagonal.total (L := L) β (point N n) (weight N n) (fun _ => 1))
      atTop (𝓝 (Spectral.partition N L β L.val)) := by
  have h := test_limit N L hβ hL (fun _ => 1) continuous_const
  simpa only [integral_const, probReal_univ, one_smul, one_mul] using h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cyclic
end
