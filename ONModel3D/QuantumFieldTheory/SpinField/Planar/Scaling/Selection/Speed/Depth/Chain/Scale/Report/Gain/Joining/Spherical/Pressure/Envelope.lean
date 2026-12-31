module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bound on the real source valid for all magnetic dimensions
with one common strict volume gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {s : ∀ j, State (V j)} {g : ∀ j, V j →L[ℝ] V j}
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

def cap (N L C ε ρ : ℝ) := exp (N*(L*C+C^3)*ε^2 * (1/(1-ρ)))

theorem envelope (h : Trajectory s g m r C L H u ρ ε)
    (hb : Bounds r C L H u ρ ε)
    (n : ℕ → ℕ) (P : ∀ j, V j → ℝ)
    (hN : 0 ≤ N) (hs : 0 ≤ b) (hδ : b*u^2 < ρ) (hρ : ρ < 1)
    (hn : ∀ j ≤ m, (n j:ℝ) ≤ N*b^(m-j))
    (hp : ∀ j ≤ m, ∃ D, Transfer 0 (g j) (.id ℝ ℝ) (P j) D r C L) :
    partition m n P (fun j => (s j).Y) ≤ cap N L C ε ρ := by
  let A := N*(L*C+C^3)*ε^2
  have hA : 0 ≤ A := by
    have := hb.linear
    have := hb.regular
    unfold A
    positivity
  have ht := Layers.sum_bound (m := m) (e := fun j => (n j:ℝ) * P j (s j).Y)
    hA (mul_nonneg hs (sq_nonneg _)) (hδ.trans hρ) (fun j hj => by
      obtain ⟨D,hD⟩ := hp j hj
      rw [one_pow,one_mul]
      exact counted h hb hj hN hs (hn j hj) hD)
  rw [partition,← Real.exp_sum,cap,Real.exp_le_exp]
  rw [one_pow] at ht
  refine ((le_abs_self _).trans ht).trans (mul_le_mul_of_nonneg_left ?_ hA)
  exact one_div_le_one_div_of_le (sub_pos.mpr hρ) (sub_le_sub_left hδ.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
