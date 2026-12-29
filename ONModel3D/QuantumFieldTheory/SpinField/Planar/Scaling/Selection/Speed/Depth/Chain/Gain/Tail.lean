module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cesaro
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Use a finite initial segment of direct estimates. The decaying
prediction factors then control the cutoff sum at any fixed fraction
of the coarse box width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

def cost (α : ℝ) (n : ℕ) : ℝ :=
  if n < 1499 then ((n:ℝ)+1)^2 else factor α n

theorem cost_nonneg (α : ℝ) (n : ℕ) : 0 ≤ cost α n := by
  unfold cost
  split
  · exact sq_nonneg _
  · exact factor_nonneg _ _

theorem cost_zero {α : ℝ} (hα : 0 < α) : Tendsto (cost α) atTop (𝓝 0) := by
  refine (factor_zero hα).congr' ?_
  filter_upwards [eventually_ge_atTop 1499] with n hn
  simp only [cost,ite_eq_right (Nat.not_lt.mpr hn)]

theorem small_cost {α C D ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) :
    ∀ᶠ m : ℕ in atTop, 1499 ≤ width m/N ∧ width m/N < width m ∧
      C * (∑ n ∈ Finset.range (width m/N), cost α n) / width m +
        D * factor α (width m/N) ≤ ε := by
  have ht : Tendsto (fun m => width m/N) atTop atTop := by
    refine tendsto_atTop.2 fun q => (eventually_ge_atTop (q*N)).mono fun m hm => ?_
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (hm.trans (by unfold width; omega))
  have ha : Tendsto (fun k : ℕ => (∑ n ∈ Finset.range k, cost α n) / k) atTop (𝓝 0) := by
    simpa only [div_eq_inv_mul] using (cost_zero hα).cesaro
  have hlim := ((ha.comp ht).const_mul |C|).add (((factor_zero hα).comp ht).const_mul D)
  rw [mul_zero,mul_zero,add_zero] at hlim
  filter_upwards [ht.eventually_ge_atTop 1499,hlim.eventually_le_const hε] with m hm hlim
  have hlt := Nat.div_lt_self (width_pos m) (show 1 < N by omega)
  simp only [Function.comp_apply] at hlim
  refine ⟨hm,hlt,(add_le_add ?_ le_rfl).trans hlim⟩
  have hs : 0 ≤ ∑ n ∈ Finset.range (width m/N), cost α n :=
    Finset.sum_nonneg fun n _ => cost_nonneg α n
  have hp : 0 < ((width m/N:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ |C| * (∑ n ∈ Finset.range (width m/N), cost α n) / width m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hs) (by positivity)
    _ ≤ |C| * ((∑ n ∈ Finset.range (width m/N), cost α n) / ((width m/N:ℕ):ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hs) hp (Nat.cast_le.mpr hlt.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
