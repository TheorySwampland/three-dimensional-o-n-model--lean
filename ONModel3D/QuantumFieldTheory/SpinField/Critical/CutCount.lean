module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutBound

/-! A bond crosses at most one concentric box. Both ends belong
to the largest box, each with multiplicity at most three for each
orientation. This gives the constant in continuity/cut.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β : ℝ} {r s : ℕ}

theorem box_subset (hrs : r ≤ s) : box r ⊆ box s := by
  intro x hx
  exact mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr hrs))

theorem crossing_disjoint (hrs : r < s) :
    Disjoint (crossing (box r)) (crossing (box s)) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨hx,hy⟩ := crossing_ends he
  rcases mem_crossing.mp he' with ⟨_,h⟩ | ⟨h,_⟩
  · exact h (box_subset hrs hy)
  · exact h (box_subset hrs hx)

theorem crossing_pairwise (R : ℕ) :
    (↑(Finset.range R) : Set ℕ).PairwiseDisjoint (fun r => crossing (box r)) := by
  intro r _ s _ hrs
  rcases lt_or_gt_of_ne hrs with h | h
  · exact crossing_disjoint h
  · exact (crossing_disjoint h).symm

theorem core_first_sum (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) :
    ∑ e ∈ Pressure.core R, spinTwoPoint ν e.1 = 3 * susceptibility ν R := by
  rw [Pressure.core,Finset.sum_product,susceptibility,Finset.mul_sum]
  simp [nsmul_eq_mul]

theorem sum_mass_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (R : ℕ) :
    ∑ r ∈ Finset.range R, mass ν r ≤ 6 * susceptibility ν R := by
  let E := (Finset.range R).biUnion fun r => crossing (box r)
  have ends {e : LatticeBond} (he : e ∈ E) : e.1 ∈ box R ∧ target e ∈ box R := by
    obtain ⟨r,hr,he⟩ := Finset.mem_biUnion.mp he
    have hi := box_subset (show r+1 ≤ R from Finset.mem_range.mp hr)
    exact ⟨hi (crossing_ends he).1,hi (crossing_ends he).2⟩
  have h₁ : ∑ e ∈ E, spinTwoPoint ν e.1 ≤ 3 * susceptibility ν R := by
    rw [← core_first_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun e he => Finset.mem_product.mpr ⟨(ends he).1,Finset.mem_univ _⟩) (fun e _ _ => hg e.1)
  have h₂ : ∑ e ∈ E, spinTwoPoint ν (target e) ≤ 3 * susceptibility ν R := by
    rw [← core_first_sum]
    refine Finset.sum_le_sum_of_injOn (fun e : LatticeBond => (target e,e.2))
      ?_ ?_ (fun e _ => le_rfl) (fun e _ _ => hg e.1)
    · rintro ⟨x,u⟩ _ ⟨y,v⟩ _ he
      obtain ⟨he,rfl⟩ := Prod.mk.inj he
      exact Prod.ext (add_right_cancel he) rfl
    · intro e he
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_product.mpr ⟨(ends hw).2,Finset.mem_univ _⟩
  unfold mass
  rw [← Finset.sum_biUnion (crossing_pairwise R)]
  simp only [edgeSum,sub_zero,Finset.sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem sum_ratio_le (hb : 0 ≤ β) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (R : ℕ) :
    ∑ r ∈ Finset.range R, ratio β ν r ≤ 12 * Real.exp 2 * β / (N:ℝ) * susceptibility ν R := by
  unfold ratio
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_mass_le hg R)
    (by positivity : 0 ≤ 2 * β * Real.exp 2 / (N:ℝ))).trans_eq (by ring)

/-- Quantitative lower bound from failure of the finite-scale test. -/
theorem linear_lower (hb : 0 < β) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (h : ∀ r, 1 ≤ ratio β ν r) (R : ℕ) :
    (N:ℝ) / (12 * Real.exp 2 * β) * R ≤ susceptibility ν R := by
  have hi := (Finset.sum_le_sum (s := Finset.range R) fun r _ => h r).trans
    (sum_ratio_le hb.le hg R)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hi
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end
