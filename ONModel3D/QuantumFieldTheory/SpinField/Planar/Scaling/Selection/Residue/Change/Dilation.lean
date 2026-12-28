module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Close
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover uniform bounds on homogeneous diagonals from evaluations
on a sphere whose radius is a power of the actual speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Dilation

open Filter Asymptotics Meet
open scoped Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {a : ι → ℝ} {n : ℕ}

def ray (a : ι → ℝ) (z : ι × E) : E := a z.1 • NormedSpace.normalize z.2

theorem size (a : ι → ℝ) :
    ray (E := E) a =O[l ×ˢ (⊤ : Filter E)] (a ∘ Prod.fst) := by
  apply isBigO_of_le
  intro z
  rw [ray, norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg (a z.1)) ?_
  by_cases hz : z.2 = 0
  · simp [hz]
  exact (NormedSpace.norm_normalize hz).le

private theorem hom (L : E [×n]→L[ℝ] F) (c : ℝ) (x : E) :
    L (fun _ => c • x) = c ^ n • L (fun _ => x) := by
  simpa using L.map_smul_univ (fun _ => c) (fun _ => x)

theorem scale {p : Family ι E F} (ha : ∀ᶠ i in l, 0 < a i)
    (h : term (p ∘ Prod.fst) n (ray a) =O[l ×ˢ (⊤ : Filter E)]
      fun z => a z.1 ^ (n+1)) :
    (fun z : ι × E => p z.1 n (fun _ => z.2)) =O[l ×ˢ ⊤]
      fun z => a z.1 * ‖z.2‖ ^ n := by
  obtain ⟨C, _, hc⟩ := h.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hc.bound, tendsto_fst.eventually ha] with z hz hz'
  change 0 < a z.1 at hz'
  let x := NormedSpace.normalize z.2
  have hu : ‖p z.1 n (fun _ => x)‖ ≤ C * a z.1 := by
    apply le_of_mul_le_mul_left _ (pow_pos hz' n)
    change ‖p z.1 n (fun _ => a z.1 • x)‖ ≤ _ at hz
    rw [hom, norm_smul, Real.norm_of_nonneg (pow_nonneg hz'.le _),
      Real.norm_of_nonneg (pow_nonneg hz'.le _), pow_succ] at hz
    exact hz.trans_eq (by ring)
  have he : p z.1 n (fun _ => z.2) = ‖z.2‖ ^ n • p z.1 n (fun _ => x) := by
    rw [← hom]
    simp only [x, NormedSpace.norm_smul_normalize]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Dilation
end
