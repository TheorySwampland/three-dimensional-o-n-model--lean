module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Contact
import Mathlib.Tactic.Positivity

/-! Checking the local activity criterion by a bound at each root cell.
A conflicting object must meet one of the neighbors of a cell in the
given support. No bound on the total number of objects is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I X : Type*}

theorem charge {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : Finset I} (t : Finset X)
    (U : X → Finset I) (h : ∀ i ∈ s, ∃ x ∈ t, i ∈ U x) :
    ∑ i ∈ s, w i ≤ ∑ x ∈ t, ∑ i ∈ U x, w i := by
  have ht (i) (hi : i ∈ s) : w i ≤ ∑ x ∈ t, if i ∈ U x then w i else 0 := by
    obtain ⟨x,hx,hu⟩ := h i hi
    have hh (y) (_ : y ∈ t) : 0 ≤ if i ∈ U y then w i else 0 :=
      by split <;> first | exact hw i | exact le_rfl
    simpa only [ite_eq_left hu] using single_le_sum hh hx
  refine (sum_le_sum ht).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2) (fun i _ _ => hw i)

/-- The common charge per possible anchor also controls the pressure
per cell. -/
theorem volume {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : Finset I) (cells : Finset X)
    (U : I → Finset X) (ha : ∀ i ∈ s, ∃ x ∈ cells, x ∈ U i)
    {B : ℝ} (hb : ∀ x ∈ cells, ∑ i ∈ s with x ∈ U i, w i ≤ B) :
    ∑ i ∈ s, w i ≤ cells.card * B := by
  have hc : ∀ i ∈ s, ∃ x ∈ cells, i ∈ s.filter fun j => x ∈ U j := by
    intro i hi
    obtain ⟨x,hx,hu⟩ := ha i hi
    exact ⟨x,hx,mem_filter.mpr ⟨hi,hu⟩⟩
  refine (charge hw cells (fun x => s.filter fun i => x ∈ U i) hc).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hb

variable {𝕜 : Type*} [NormedField 𝕜] {G : Gas I} {s : Finset I}

def weighted (U : I → Finset X) (a : I → 𝕜) (α : ℝ) (i : I) :=
  ‖a i‖ * exp ((U i).card * α)

theorem weight_nonneg (U : I → Finset X) (a : I → 𝕜) (α : ℝ) (i : I) :
    0 ≤ weighted U a α i := mul_nonneg (norm_nonneg _) (exp_pos _).le

/-- The root-cell form permits arbitrarily many coincident or
differently labelled supports. -/
theorem rooted (U : I → Finset X) (N : X → Finset X) {a : I → 𝕜} {α B : ℝ}
    (hc : ∀ i ∈ s, ∀ j ∈ s, G.clash i j → ∃ x ∈ U i, ∃ y ∈ N x, y ∈ U j)
    (hn : ∀ x, (N x).card * B ≤ α)
    (hr : ∀ x, ∑ i ∈ s with x ∈ U i, weighted U a α i ≤ B) :
    G.Small a (weighted U a α) s := by
  let w := weighted U a α
  have hw : ∀ i, 0 ≤ w i := weight_nonneg _ _ _
  let V (x : X) := s.filter fun i => ∃ y ∈ N x, y ∈ U i
  have hv (x : X) : ∑ i ∈ V x, w i ≤ α := by
    have he : ∀ i ∈ V x, ∃ y ∈ N x, i ∈ s.filter fun j => y ∈ U j := by
      intro i hi
      obtain ⟨hh,y,hy,hu⟩ := mem_filter.mp hi
      exact ⟨y,hy,mem_filter.mpr ⟨hh,hu⟩⟩
    refine (charge hw (N x) (fun y => s.filter fun i => y ∈ U i) he).trans ?_
    refine le_trans ?_ (hn x)
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := N x) (fun y _ => hr y)
  refine ⟨fun i _ => hw i,fun i hi => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (norm_nonneg _)⟩
  have he : ∀ j ∈ G.contact s i, ∃ x ∈ U i, j ∈ V x := by
    intro j hj
    obtain ⟨hs,he⟩ := mem_filter.mp hj
    obtain ⟨x,hx,hy⟩ := hc i hi j hs he
    exact ⟨x,hx,mem_filter.mpr ⟨hs,hy⟩⟩
  refine (charge hw (U i) V he).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := U i) (fun x _ => hv x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
