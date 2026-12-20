module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadJoin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.SpreadGrid
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select a family of boxes from a fixed finite list using the distance
property of a path. See continuity/scalar-variance/path.md, lines 5–38. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

private theorem spread_height {r R : ℕ} (hr : 1 ≤ r) (hR : 2*r ≤ R) :
    ∃ n : ℕ, 2*(16^n*r) ≤ R ∧ R < 32*(16^n*r) := by
  have hd : 0 < 2*r := by positivity
  have hq : 1 ≤ R/(2*r) := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  let n := Nat.log 16 (R/(2*r))
  refine ⟨n, ?_, ?_⟩
  · rw [show 2*(16^n*r) = 16^n*(2*r) by ring]
    exact (Nat.le_div_iff_mul_le hd).mp (Nat.pow_log_le_self 16 (Nat.ne_of_gt hq))
  · rw [show 32*(16^n*r) = 16^(n+1)*(2*r) by rw [pow_succ]; ring]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self (by decide) _)

private theorem spread_select {r R w : ℕ} (hr : 1 ≤ r) (hw : 33 ≤ w)
    {P : Set Site} (hP : ∀ p ∈ P, ∀ a : ℕ, 2*a ≤ R → ∃ q ∈ P, dist p q = (a:ℝ))
    (n : ℕ) (hn : 2*(16^n*r) ≤ R) {p c : Site} (hp : p ∈ P)
    (hc : dist p c ≤ ((16^n*r : ℕ):ℝ)) :
    ∃ C ∈ spreadList (box w) r n c, SpreadAt r n p C ∧
      ∀ b ∈ C, ∃ v ∈ P, v ∈ move b (box r) := by
  induction n generalizing p c with
  | zero =>
    simp only [pow_zero, one_mul] at hc
    refine ⟨{c}, by simp [spreadList], SpreadAt.leaf hr hc, ?_⟩
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact ⟨p, hp, mem_cell_iff.mpr hc⟩
  | succ n ih =>
    obtain ⟨q, hq, hd⟩ := hP p hp _ hn
    have ha : 0 < 16^n*r := by positivity
    have hn' : 2*(16^n*r) ≤ R := by
      rw [pow_succ', mul_assoc 16] at hn
      omega
    rw [pow_succ', mul_assoc 16, Nat.cast_mul, Nat.cast_ofNat] at hc hd
    have hp' : dist p c ≤ 32 * ((16^n*r : ℕ):ℝ) :=
      hc.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    have hq' : dist q c ≤ 32 * ((16^n*r : ℕ):ℝ) := by
      linarith [dist_triangle q p c, dist_comm p q]
    obtain ⟨u,hu,hcu⟩ := spread_grid hw ha hp'
    obtain ⟨v,hv,hcv⟩ := spread_grid hw ha hq'
    obtain ⟨C,hC,hs,hcp⟩ := ih hn' hp hcu
    obtain ⟨D,hD,hs',hdp⟩ := ih hn' hq hcv
    push_cast at hd
    refine ⟨C ∪ D, mem_spreadList_succ hu hv hC hD, SpreadAt.join hr hs hs' hd, ?_⟩
    intro b hb
    exact (Finset.mem_union.mp hb).elim (hcp b) (hdp b)

/-- The candidate list depends only on the root and the two length scales.
All subfamilies obey the same pointwise bound. -/
theorem exists_spread (x : Site) {r R : ℕ} (hr : 1 ≤ r) (hR : 2*r ≤ R) :
    ∃ (k : ℕ) (A : Finset (Finset Site)), 0 < k ∧ 2*r*k^4 ≤ R ∧ R < 32*r*k^4 ∧
      A.card ≤ spreadCount^k ∧
      (∀ C ∈ A, C.card = k ∧ Separated r C ∧ ∀ S ⊆ C, ∀ u ∈ cells r S,
        (∑ v ∈ cells r S, (1 + dist u v)⁻¹) ≤ spreadEnergy * (r:ℝ)^2) ∧
      ∀ P : Set Site, x ∈ P →
        (∀ p ∈ P, ∀ a : ℕ, 2*a ≤ R → ∃ q ∈ P, dist p q = (a:ℝ)) →
        ∃ C ∈ A, ∀ c ∈ C, ∃ p ∈ P, p ∈ move c (box r) := by
  classical
  obtain ⟨n, hn, hu⟩ := spread_height hr hR
  obtain ⟨w, hw, hcard⟩ : ∃ w : ℕ, 33 ≤ w ∧ (box w).card^2 = spreadCount := by
    refine ⟨33, le_rfl, ?_⟩
    rw [Pressure.box_card 33]
    rfl
  let A := (spreadList (box w) r n x).filter (SpreadAt r n x)
  have he : ((2:ℕ)^n)^4 = 16^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  refine ⟨2^n, A, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he, mul_assoc, Nat.mul_comm r]
    exact hn
  · rw [he, mul_assoc, Nat.mul_comm r]
    exact hu
  · refine (Finset.card_filter_le _ _).trans ((card_spreadList _ _ _ _).trans ?_)
    rw [hcard]
    exact Nat.pow_le_pow_right spreadCount_pos (Nat.sub_le _ _)
  · intro C hC
    have h : SpreadAt r n x C := (Finset.mem_filter.mp hC).2
    exact ⟨h.size, h.separated, fun _ hs _ hu => h.subfamily hs hu⟩
  · intro P hx hP
    obtain ⟨C, hC, hs, hh⟩ := spread_select hr hw hP n hn (c := x) hx (by simp)
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, hs⟩, hh⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
