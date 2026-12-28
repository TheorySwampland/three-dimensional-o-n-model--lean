module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Volume control of the finite pressure and a sharper bound for
the deletion of a single object. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I 𝕜 : Type*} [NormedField 𝕜] {G : Gas I} {s : Finset I} {w : I → ℝ}

theorem Small.upper {a : I → 𝕜} (h : G.Small a w s) :
    ‖G.partition a s‖ ≤ exp (∑ i ∈ s, w i) := by
  unfold partition
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_prod]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset G.Allowed s.powerset)
    (by intros; positivity)).trans ?_
  rw [← prod_one_add,exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
  have he : 1 ≤ exp (∑ j ∈ G.contact s i, w j) :=
    one_le_exp_iff.mpr (sum_nonneg fun j hj => h.nonneg j (mem_filter.mp hj).1)
  have hm : ‖a i‖ ≤ w i :=
    (le_mul_of_one_le_right (norm_nonneg _) he).trans (h.local_bound i hi)
  linarith only [hm,add_one_le_exp (w i)]

theorem Small.norm_pressure {a : I → ℝ} (h : G.Small a w s) :
    |G.pressure a s| ≤ ∑ i ∈ s, w i := by
  have hu := h.upper
  have hl := h.lower
  have hp := h.positive
  rw [Real.norm_eq_abs, abs_of_pos hp] at hu hl
  rw [pressure,abs_le,le_log_iff_exp_le hp,log_le_iff_le_exp hp,exp_neg]
  exact ⟨(inv_le_iff_one_le_mul₀' (exp_pos _)).mpr hl,hu⟩

theorem Small.relative {a : I → 𝕜} {i : I} (hi : i ∉ s) (h : G.Small a w (insert i s)) :
    ‖G.partition a (insert i s) / G.partition a s - 1‖ ≤ w i / exp (w i) := by
  have hb := h.restrict (subset_insert i s)
  have hn := hb.nonzero
  have he := h.change hi (hb.ratio (G.avoid_subset s {i}))
  rw [G.insert_eq a hi,add_div,div_self hn,add_sub_cancel_left,norm_div,
    div_le_div_iff₀ (norm_pos_iff.mpr hn) (exp_pos _),mul_comm _ (exp _)]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
