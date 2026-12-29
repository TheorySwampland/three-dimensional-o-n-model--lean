module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Rate
import Mathlib.Algebra.Order.Floor.Semifield

/-! At a fixed grid ratio the rounded width has a positive limiting
fraction, so it stays on the same level filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Filter
open Stress.Fixed.Gap.Screen
open scoped Topology

private theorem width_ratio {M : ℕ} (hM : 128 ≤ M) :
    Tendsto (fun R : ℕ => (Grid.width M R:ℝ)/R) atTop (𝓝 (((M:ℝ)^5)⁻¹)) := by
  have hM₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ((tendsto_nat_floor_mul_div_atTop (show 0 ≤ ((M:ℝ)^5)⁻¹ by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun R => ?_
  have he : ⌊((M:ℝ)^5)⁻¹ * (R:ℝ)⌋₊ = Grid.width M R := by
    rw [Grid.width,← Nat.floor_div_eq_div (K := ℝ),Nat.cast_pow,div_eq_inv_mul]
  exact congrArg (fun r : ℕ => (r:ℝ)/R) he

theorem width_level {u : ℕ → ℕ} {M : ℕ} (hM : 128 ≤ M) :
    Tendsto (Grid.width M) (level u) (level u) := by
  intro A hA
  change ∀ᶠ R in level u, Grid.width M R ∈ A
  refine eventually_level.mpr fun n hn hg t ht hr => ?_
  have hR : 0 < ((M:ℝ)^5)⁻¹ := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (by omega)) 5)
  have hratio : Tendsto (fun j => (Grid.width M (n j):ℝ)/u j) atTop
      (𝓝 ((((M:ℝ)^5)⁻¹)*t)) := by
    refine (((width_ratio hM).comp hg).mul hr).congr fun j => ?_
    have hj : (n j:ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn j)).ne'
    change ((Grid.width M (n j):ℝ)/n j)*((n j:ℝ)/u j) = _
    rw [div_eq_mul_inv (n j:ℝ) (u j:ℝ),← mul_assoc,div_mul_cancel₀ _ hj,← div_eq_mul_inv]
  exact (tendsto_level ((Grid.width_grows hM).comp hg) (mul_pos hR ht) hratio).eventually hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
