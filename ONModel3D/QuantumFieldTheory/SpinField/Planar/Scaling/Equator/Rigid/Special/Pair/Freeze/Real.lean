module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Return to the physical fourth power at logarithmic observation times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open Peak.Wall (terminal tendsto_terminal)
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

theorem real_zero (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (j : Fin 3)
    (hz : ∀ d : ℝ, 0 < d → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ i in l,
      let n := terminal (t i)
      let U := Net.reading W ν Y k
      (n:ℝ)^4 * Shell.mirror ν (divergence (U ((n:ℝ)*ε) (depth A ε)) j) ⌊ρ/2*n⌋₊ < d) :
    Tendsto (fun i =>
      let n := terminal (t i)
      let U := Net.reading W ν Y k
      Real.exp (t i)^4 * Shell.mirror ν (divergence (reading U (reportScale α κ) A n) j) ⌊ρ*n⌋₊)
      l (𝓝 0) := by
  have hn := tendsto_terminal.comp ht
  have hz' := (freeze_zero hν hk hA hp hU hr hρ hu hn j hz).const_mul ((2:ℝ)^4)
  rw [mul_zero] at hz'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz'
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (Shell.mirror_nonneg ..)) ?_
  filter_upwards [hn.eventually_ge_atTop 1] with i hi
  have h₁ : (1:ℝ) ≤ terminal (t i) := by exact_mod_cast (show 1 ≤ terminal (t i) from hi)
  have h₂ : Real.exp (t i) < (terminal (t i):ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : Real.exp (t i) ≤ 2*(terminal (t i):ℝ) := by linarith only [h₁,h₂]
  dsimp only
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h₃ 4)
    (Shell.mirror_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
