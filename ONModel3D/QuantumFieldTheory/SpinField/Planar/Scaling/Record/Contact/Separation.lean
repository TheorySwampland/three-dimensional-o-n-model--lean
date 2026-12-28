module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Weight

/-! A finite-volume version of the separation step. Every failure
of the annular exclusion increases the packing count. The charge for
that failure is paid only once, irrespective of how many times the
bridges revisit the same site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Filter NonGaussian Threshold
open IntegerCharge.Growth.History (State)
open scoped Classical

/-- All common sites satisfy the same macroscopic endpoint restrictions. -/
@[expose] noncomputable def crossing (V : Annulus) (j : ℕ) {N : ℕ} (u v : Leg N) : ℕ :=
  if common u v ⊆ interior V.C V.a V.A j u v then meeting V.C V.a V.A j u v else 0

/-- Every pair of meetings is either near or far. The test concerns the
whole words before either middle section is replaced. -/
@[expose] noncomputable def isolated (V : Annulus) (j s t : ℕ) {N : ℕ} (u v : Leg N) : ℕ :=
  if Apart s t (common u v) then crossing V j u v else 0

variable {N j s t : ℕ} {V : Annulus}

theorem crossing_le (V : Annulus) (j : ℕ) (u v : Leg N) :
    crossing V j u v ≤ meeting V.C V.a V.A j u v := by
  unfold crossing
  split <;> simp

theorem meeting_one (V : Annulus) (j : ℕ) (u v : Leg N) :
    meeting V.C V.a V.A j u v ≤ 1 := by
  unfold meeting
  split <;> decide

theorem crossing_one (V : Annulus) (j : ℕ) (u v : Leg N) : crossing V j u v ≤ 1 :=
  (crossing_le V j u v).trans (meeting_one V j u v)

theorem isolated_one (V : Annulus) (j s t : ℕ) (u v : Leg N) : isolated V j s t u v ≤ 1 := by
  unfold isolated
  split
  · exact crossing_one V j u v
  · exact Nat.zero_le _

theorem extra (V : Annulus) (j : ℕ) (h : 4*t ≤ s) (u v : Leg N) :
    crossing V j u v + count V.C V.a V.A j s u v ≤
      isolated V j s t u v + count V.C V.a V.A j t u v := by
  have hm : count V.C V.a V.A j s u v ≤ count V.C V.a V.A j t u v :=
    packing_anti _ (by omega)
  unfold isolated
  split
  · exact Nat.add_le_add_left hm _
  · rename_i hn
    unfold crossing
    split
    · rename_i hs
      have he : common u v = interior V.C V.a V.A j u v :=
        Finset.Subset.antisymm hs (Finset.filter_subset _ _)
      rw [he] at hn
      have ht := lt_of_not_ge (mt (apart_of_packing h) hn)
      have hh := meeting_one V j u v
      unfold count
      omega
    · simpa using hm

theorem isolation_cost (ν : State) (V : Annulus) (N j : ℕ) (h : 4*t ≤ s) :
    cost ν j (crossing V j (N := N)) + cost ν j (count (N := N) V.C V.a V.A j s) ≤
      cost ν j (isolated V j s t (N := N)) + cost ν j (count (N := N) V.C V.a V.A j t) := by
  have hs := bounded_count N V.C V.a V.A j s
  have ht := bounded_count N V.C V.a V.A j t
  have hc : Bounded (crossing V j (N := N)) := ⟨1,crossing_one V j⟩
  have hi : Bounded (isolated V j s t (N := N)) := ⟨1,isolated_one V j s t⟩
  unfold cost
  rw [← add_div,← add_div,← mean_add _ _ hc hs,← mean_add _ _ hi ht]
  refine div_le_div_of_nonneg_right (mean_le _ _ ?_ (extra V j h)) (sq_nonneg _)
  exact ⟨1 + (box (V.C * 2^j)).card,fun u v =>
    Nat.add_le_add (isolated_one V j s t u v) (count_le ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
