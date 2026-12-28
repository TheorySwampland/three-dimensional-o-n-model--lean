module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Product
import Mathlib.Tactic.Positivity

/-! Equality of moving expansions up to every power of the speed. The
product filter makes the coefficient constants independent of the test
direction, even on infinite-dimensional spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet

variable {ι E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter ι} {w : ι → ℝ}

def Close (l : Filter ι) (w : ι → ℝ) (p q : Family ι E F) : Prop :=
  ∀ n N : ℕ, (fun z : ι × E => p z.1 n (fun _ => z.2) - q z.1 n (fun _ => z.2))
    =O[l ×ˢ ⊤] fun z => w z.1 ^ N * ‖z.2‖ ^ n

def apply (p : Family ι E (F →L[ℝ] G)) (q : Family ι E F) : Family ι E G :=
  product (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) p q

theorem apply_diag (p : Family ι E (F →L[ℝ] G)) (q : Family ι E F) (t : ι) (n : ℕ) (x : E) :
    apply p q t n (fun _ => x) = productTerm p q t x n :=
  diag _ _ _ _ _ _

theorem factor_iff_close {p : Family ι E G} {q : Family ι E F} {B : Family ι E (F →L[ℝ] G)}
    (hw : ∀ᶠ t in l, 0 ≤ w t) :
    Factor l w p q B ↔ BoundedCoeff l B ∧ Close l w p (apply B q) := by
  constructor
  · intro h
    refine ⟨h.bounded, fun n N => ?_⟩
    obtain ⟨C, _, he⟩ := h.coeff n N
    have ht : Tendsto Prod.fst (l ×ˢ (⊤ : Filter E)) l := tendsto_fst
    refine IsBigO.of_bound C ?_
    filter_upwards [ht.eventually he, ht.eventually hw] with z hz hz'
    rw [apply_diag, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz' _) (by positivity)),
      ← mul_assoc]
    exact hz _
  rintro ⟨hB, h⟩
  refine ⟨hB, fun n N => ?_⟩
  obtain ⟨C, hC, he⟩ := (h n N).exists_pos
  obtain ⟨d, hd, e, he', hde⟩ := eventually_prod_iff.mp he.bound
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd, hw] with t ht hw' x
  have hi := hde ht (eventually_top.mp he' x)
  rw [apply_diag, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw' _) (by positivity)),
    ← mul_assoc] at hi
  exact hi

theorem term_uniform {p : Family ι E F} (hp : BoundedCoeff l p) (n : ℕ) :
    (fun z : ι × E => p z.1 n (fun _ => z.2)) =O[l ×ˢ ⊤] fun z => ‖z.2‖ ^ n := by
  have hb : BoundedCoeff (l ×ˢ (⊤ : Filter E)) (p ∘ Prod.fst) :=
    fun i => (hp i).comp_tendsto tendsto_fst
  exact hb.term_le n Prod.snd

namespace Close

variable {p q r : Family ι E F}

theorem of_diag (he : ∀ t n x, p t n (fun _ => x) = q t n (fun _ => x)) :
    Close l w p q := by
  intro n N
  refine IsBigO.of_bound 0 (Eventually.of_forall fun z => ?_)
  rw [he, sub_self, norm_zero, zero_mul]

theorem refl (p : Family ι E F) : Close l w p p := of_diag fun _ _ _ => rfl

theorem symm (h : Close l w p q) : Close l w q p := by
  intro n N
  exact (h n N).neg_left.congr_left fun _ => neg_sub _ _

theorem trans (h : Close l w p q) (h' : Close l w q r) : Close l w p r := by
  intro n N
  exact ((h n N).add (h' n N)).congr_left fun _ => sub_add_sub_cancel _ _ _

theorem left (h : Close l w p q) (B : F →L[ℝ] G →L[ℝ] H) {u : Family ι E G}
    (hu : BoundedCoeff l u) : Close l w (product B p u) (product B q u) := by
  intro n N
  simp only [diag, ← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun i (z : ι × E) =>
    B (p z.1 i fun _ => z.2) (u z.1 (n-i) fun _ => z.2) -
    B (q z.1 i fun _ => z.2) (u z.1 (n-i) fun _ => z.2)) ?_
  intro i hi
  have he := apply_bound ((B.isBigO_comp _ _).trans (h i N)) (term_uniform hu (n-i))
  simpa only [map_sub, sub_apply, mul_assoc, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] using! he

theorem right (h : Close l w p q) (B : G →L[ℝ] F →L[ℝ] H) {u : Family ι E G}
    (hu : BoundedCoeff l u) : Close l w (product B u p) (product B u q) := by
  intro n N
  simp only [diag, ← sum_sub_distrib]
  refine IsBigO.fun_sum (A := fun i (z : ι × E) =>
    B (u z.1 i fun _ => z.2) (p z.1 (n-i) fun _ => z.2) -
    B (u z.1 i fun _ => z.2) (q z.1 (n-i) fun _ => z.2)) ?_
  intro i hi
  have he := apply_bound ((B.flip.isBigO_comp _ _).trans (h (n-i) N)) (term_uniform hu i)
  simpa only [map_sub, sub_apply, ContinuousLinearMap.flip_apply, mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))] using! he

end Close
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
end
