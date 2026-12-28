module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Time

/-! An actual time mark changes the word weight by the terminal
decrease of the squared radius at the marked site. On summing over
words this is exactly half the double insertion in the free graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Threshold Bridge StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (State)
open scoped ENNReal Classical

variable {ν : State} {N j : ℕ}

@[expose] noncomputable def markedWord (N : ℕ) (e : Site × Site) (x : Site)
    (w : List ↥(box N)) : ℝ≥0∞ :=
  if h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N then
    Marked.read (freeGraph betaChi_pos.le (box N)) 1 ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩
      (fun r => ENNReal.ofReal (1 - r ⟨x,h.2.2⟩)) w
  else 0

@[expose] noncomputable def insertion (N : ℕ) (e : Site × Site) (x : Site) :=
  if e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N then
    fourPoint (XY.freeLaw betaChi (box N)) e.1 e.2 x x / 2 else 0

theorem marked_total (N : ℕ) (e : Site × Site) (x : Site) :
    (∑' w, markedWord N e x w) = ENNReal.ofReal (insertion N e x) := by
  by_cases h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N
  · let a : ↥(box N) := ⟨e.1,h.1⟩
    let b : ↥(box N) := ⟨e.2,h.2.1⟩
    let y : ↥(box N) := ⟨x,h.2.2⟩
    have hp := Marked.first (freeGraph betaChi_pos.le (box N)) zero_le_one le_rfl a b
      (Y := {y}) (fun _ _ => rfl) one_pos
    simp only [Marked.unitTime,Marked.stay,Finset.sum_singleton,div_one,pairResponse_eq,
      Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul,sq,freeGraph_fourPoint] at hp
    simp only [markedWord,insertion,dite_eq_left h,ite_eq_left h]
    exact hp
  simp [markedWord,insertion,h]

theorem insertion_nonneg (N : ℕ) (e : Site × Site) (x : Site) :
    0 ≤ insertion N e x := by
  unfold insertion
  split
  · rename_i h
    apply div_nonneg _ zero_le_two
    exact (XY.fourier_nonneg _ (freeGraph betaChi_pos.le (box N)).nonneg _).trans_eq
      (freeGraph_fourPoint betaChi_pos.le (box N) ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩
        ⟨x,h.2.2⟩ ⟨x,h.2.2⟩)
  exact le_rfl

@[expose] noncomputable def marked (ν : State) (N j : ℕ) (x : Site) : Table N where
  value u := if u.1 ∈ window j then
    ENNReal.ofReal (unit ν j) * markedWord N u.1 x u.2 else 0
  finite := by
    rw [tsum_prod',tsum_eq_sum (s := window j)]
    · apply ENNReal.sum_ne_top.mpr
      intro e he
      simp only [ite_eq_left he,ENNReal.tsum_mul_left,marked_total]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · intro e he
      simp [he]

theorem marked_read (hν : IsFreeBoundaryState betaChi ν) (x : Site)
    {E : Finset (Site × Site)} (he : E ⊆ window j) :
    (marked ν N j x).read (fun u => u.1 ∈ E) =
      unit ν j * ∑ e ∈ E, insertion N e x := by
  unfold Table.read Table.raw
  rw [tsum_prod',tsum_eq_sum (s := E)]
  · have heq : (∑ e ∈ E, ∑' w, @ite ℝ≥0∞ (e ∈ E) (Classical.propDecidable _) ((marked ν N j x).value (e,w)) 0) =
        ENNReal.ofReal (unit ν j) * ∑ e ∈ E, ENNReal.ofReal (insertion N e x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e h => ?_
      simp only [marked,ite_eq_left h,ite_eq_left (he h),ENNReal.tsum_mul_left,marked_total]
    refine (congrArg ENNReal.toReal heq).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => insertion_nonneg ..),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (unit_pos hν j).le,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => insertion_nonneg ..)]
  · intro e h
    simp [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
