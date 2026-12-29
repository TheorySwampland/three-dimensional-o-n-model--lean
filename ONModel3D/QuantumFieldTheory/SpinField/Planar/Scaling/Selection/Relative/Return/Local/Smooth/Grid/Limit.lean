module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Local
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel

/-! Summing the consecutive rounded differences gives one coherent
limit on the open set and uniform convergence on smaller balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter Finset Metric
open scoped Topology

theorem summable_mesh_mul_pow {b : ℕ} (hb : 1 < b) (C : ℝ) (N d : ℕ) :
    Summable (fun k : ℕ => C*(k+d:ℝ)^N*mesh b k) := by
  let ρ := (b:ℝ)⁻¹
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hρ : 0 < ρ := inv_pos.mpr (zero_lt_one.trans hb')
  have hρ' : ‖ρ‖ < 1 := (Real.norm_of_nonneg hρ.le).trans_lt (inv_lt_one_of_one_lt₀ hb')
  have hs := (summable_nat_add_iff (f := fun k : ℕ => (k:ℝ)^N*ρ^k) d).mpr
    (summable_pow_mul_geometric_of_norm_lt_one N hρ')
  refine (hs.mul_left (C*(ρ^d)⁻¹)).congr fun k => ?_
  have hm : mesh b k = ρ^k := by rw [mesh,inv_pow]
  rw [Nat.cast_add,pow_add,hm]
  change (C*(ρ^d)⁻¹)*((k+d:ℝ)^N*(ρ^k*ρ^d)) = C*(k+d:ℝ)^N*ρ^k
  calc
    _ = ((ρ^d)⁻¹*ρ^d)*(C*(k+d:ℝ)^N*ρ^k) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (pow_pos hρ _).ne',one_mul]

variable {I E : Type} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def limit (b : ℕ) (F : ℕ → (I → ℤ) → E) (w : List I) (y : I → ℝ) : E :=
  limUnder atTop (fun k => sample b F w k y)

theorem sample_uniform {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)} {F : ℕ → (I → ℤ) → E}
    (hF : Estimates b U F) (w : List I) {c : I → ℝ} {R : ℝ} (hR : 0 < R)
    (hK : closedBall c (2*R) ⊆ U) :
    TendstoUniformlyOn (sample b F w) (limit b F w) atTop (closedBall c R) := by
  obtain ⟨N,C,_,h⟩ := sample_step hb hF w hR hK
  let f := sample b F w
  let Δ (n : ℕ) (y : I → ℝ) := f (n+1) y-f n y
  let g (y : I → ℝ) := f 0 y+∑' n, Δ n y
  have hsum := tendstoUniformlyOn_tsum_nat_eventually
    (summable_mesh_mul_pow hb C N 2) (f := Δ) (s := closedBall c R) h
  have hu : TendstoUniformlyOn f g atTop (closedBall c R) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hsum ε hε] with n hn y hy
    have he : f n y = f 0 y+∑ j ∈ range n, Δ j y := by
      dsimp only [Δ]
      rw [sum_range_sub (fun k => f k y)]
      abel
    change dist (f 0 y+∑' j, Δ j y) (f n y) < ε
    rw [he,dist_add_left]
    exact hn y hy
  exact hu.congr_right fun y hy => (hu.tendsto_at hy).limUnder_eq.symm

theorem sample_tendsto {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)} (hU : IsOpen U)
    {F : ℕ → (I → ℤ) → E} (hF : Estimates b U F) (w : List I) {y : I → ℝ} (hy : y ∈ U) :
    Tendsto (fun k => sample b F w k y) atTop (𝓝 (limit b F w y)) := by
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU y hy
  have hsub : closedBall y (2*(R/3)) ⊆ U := fun x hx =>
    hRU ((mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith only [hR]))) : x ∈ ball y R)
  exact (sample_uniform hb hF w (by positivity) hsub).tendsto_at (mem_closedBall_self (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
