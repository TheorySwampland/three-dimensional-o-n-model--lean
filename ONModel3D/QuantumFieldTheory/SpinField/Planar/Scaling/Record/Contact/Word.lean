module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Hit

/-! The one-bridge measure on the complete spatial word, summed over
both endpoint labels. The denominator of the mean still counts all
endpoint pairs after restricting the endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian.Bridge Thermal.Length
open scoped ENNReal Classical

abbrev Leg (N : ℕ) := (Site × Site) × List ↥(box N)

@[expose] def window (j : ℕ) := box (2^j) ×ˢ box (2^j)

variable {β a A : ℝ} {N i j t : ℕ} {z : Site}

@[expose] noncomputable def word (hb : 0 ≤ β) (N : ℕ) (e : Site × Site)
    (w : List ↥(box N)) : ℝ≥0∞ :=
  if h : e.1 ∈ box N ∧ e.2 ∈ box N then
    ordinary (freeGraph hb (box N)) 1 ⟨e.1,h.1⟩ ⟨e.2,h.2⟩ w else 0

@[expose] noncomputable def weight (hb : 0 ≤ β) (j : ℕ) (u : Leg N) : ℝ≥0∞ :=
  if u.1 ∈ window j then word hb N u.1 u.2 else 0

/-- Endpoint restriction and a hit, with no change of normalization. -/
@[expose] noncomputable def visit (a A : ℝ) (j t : ℕ) (z : Site) (u : Leg N) : ℕ :=
  if u.1 ∈ ends a A j z ∧ ∃ x ∈ u.2, x.val - z ∈ box t then 1 else 0

theorem word_total (hb : 0 ≤ β) (N : ℕ) (e : Site × Site) :
    (∑' w, word hb N e w) = ENNReal.ofReal (freeResponse hb (box N) e.1 e.2) := by
  by_cases h : e.1 ∈ box N ∧ e.2 ∈ box N
  · simp only [word,freeResponse,dite_eq_left h]
    exact ordinary_total _ zero_le_one _ _
  simp [word,freeResponse,h]

theorem weight_total (hb : 0 ≤ β) (N j : ℕ) :
    (∑' u : Leg N, weight hb j u) =
      ∑ e ∈ window j, ENNReal.ofReal (freeResponse hb (box N) e.1 e.2) := by
  rw [tsum_prod',tsum_eq_sum (s := window j)]
  · refine Finset.sum_congr rfl fun e he => ?_
    simp only [weight,ite_eq_left he,word_total]
  · intro e he
    simp [weight,he]

theorem weight_finite (hb : 0 ≤ β) (N j : ℕ) :
    (∑' u : Leg N, weight hb j u) ≠ ⊤ := by
  rw [weight_total]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

private theorem read_visit (hb : 0 ≤ β) (e : Site × Site) (he : e ∈ ends a A j z) :
    (∑' w : List ↥(box N), (visit a A j t z (e,w) : ℝ≥0∞) * weight hb j (e,w)).toReal =
      hit hb N t z e := by
  have hm : e ∈ window j := (Finset.mem_filter.mp he).1
  unfold hit
  split
  · rename_i h
    simp only [weight,word,ite_eq_left hm,dite_eq_left h,visit,he,true_and,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,tested]
  · rename_i h
    simp [weight,word,h]

theorem read_mean (hb : 0 ≤ β) (a A : ℝ) (N j t : ℕ) (z : Site) :
    (∑' u : Leg N, (visit a A j t z u : ℝ≥0∞) * weight hb j u).toReal /
      ((window j).card : ℝ) = meanHit hb a A N t j z := by
  rw [tsum_prod',tsum_eq_sum (s := ends a A j z)]
  · rw [ENNReal.toReal_sum]
    · exact congrArg (· / ((window j).card : ℝ))
        (Finset.sum_congr rfl fun e he => read_visit hb e he)
    · intro e he
      refine ne_of_lt ((tsum_le_tsum (g := word hb N e) (fun w => ?_)).trans_lt ?_)
      · have hm : e ∈ window j := (Finset.mem_filter.mp he).1
        simp only [weight,ite_eq_left hm,visit]
        split <;> simp
      · rw [word_total]
        exact ENNReal.ofReal_lt_top
  · intro e he
    simp [visit,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
