module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction.Field

/-! Diagonal identities determine all restrictions to one-dimensional
arcs. For the magnetic column map only the positive degrees enter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Filter Finset Meet Selection.Path FormalMultilinearSeries
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p q : FormalMultilinearSeries ℝ E F} {v : FormalMultilinearSeries ℝ ℝ E}

theorem comp_of_diagonal (h : ∀ i, ∀ x : E, p i (fun _ => x) = q i (fun _ => x))
    (hv : v 0 = 0) (m : ℕ) : (p.comp v).coeff m = (q.comp v).coeff m := by
  have ht := composed (bounded_fixed (l := pure ()) v) (fun _ => hv) (bounded_fixed q) m
  have hu := composed (bounded_fixed (l := pure ()) v) (fun _ => hv) (bounded_fixed p) m
  have hn : Tendsto (fun _ : Unit => (p.comp v).coeff m - (q.comp v).coeff m)
      (pure ()) (𝓝 0) := by
    refine extract (u := fun i (_ : Unit) => (p.comp v).coeff i - (q.comp v).coeff i)
      (m := m) ((ht.sub hu).congr_left fun x => ?_) le_rfl
    simp only [jet_eq_sum, term, Function.comp_apply, h, sub_sub_sub_cancel_left, poly, pull,
      smul_sub, sum_sub_distrib]
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hn)

theorem linear_coeff (P : F →L[ℝ] G) (p : FormalMultilinearSeries ℝ E F)
    (v : FormalMultilinearSeries ℝ ℝ E) (i : ℕ) :
    ((P.compFormalMultilinearSeries p).comp v).coeff i = P ((p.comp v).coeff i) := by
  rw [comp_coeff, comp_coeff, map_sum]
  rfl

theorem projection (P : F →L[ℝ] G) {φ : FormalMultilinearSeries ℝ E G}
    (h : ∀ i, 0 < i → ∀ x : E, φ i (fun _ => x) = P (p i (fun _ => x)))
    (hv : v 0 = 0) :
    euler (φ.comp v).coeff = P ∘ euler (p.comp v).coeff := by
  have hc : ∀ i, ∀ x : E, φ.removeZero i (fun _ => x) =
      (P.compFormalMultilinearSeries p).removeZero i (fun _ => x) := by
    rintro (_|i) x
    · rfl
    rw [removeZero_of_pos _ (Nat.succ_pos _), removeZero_of_pos _ (Nat.succ_pos _)]
    exact h _ (Nat.succ_pos _) x
  funext i
  rcases i with _ | i
  · simp
  have he := comp_of_diagonal hc hv (i+1)
  unfold coeff at he
  rw [removeZero_comp_of_pos _ _ (Nat.succ_pos _), removeZero_comp_of_pos _ _ (Nat.succ_pos _)] at he
  change (φ.comp v).coeff (i+1) = ((P.compFormalMultilinearSeries p).comp v).coeff (i+1) at he
  simp only [Function.comp_apply, euler, he, linear_coeff, map_nsmul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
