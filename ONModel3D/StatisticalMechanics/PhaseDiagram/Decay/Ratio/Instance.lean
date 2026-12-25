module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Model
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Bound

/-! The steps between two scales of a state form a chain,
non-gaussianity/summable/triangle.md, (3), (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset MeasureTheory
open Duration (Window window windowed two)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ e : ℕ → ℝ}

theorem IsSource.mono {p : Window} {r s : ℕ} (h : IsSource p r) (hrs : r ≤ s) : IsSource p s :=
  ⟨h.nonneg, h.total, h.support.trans (box_mono hrs)⟩

/-- The regularized form is positive on the formal basis. -/
theorem regular_pos (hp : Positive i j ν) {p : Window} (hp0 : 0 ≤ p) (a : ℕ) {n m : ℕ}
    (hm : m < n) {ε : ℝ} (hε : 0 < ε) {x : ℕ → ℝ}
    (hx : x ∈ Submodule.span ℝ (basis '' Set.Iio m)) :
    0 < regular i j ν p a n ε (basis m - x) (basis m - x) := by
  rw [regular_apply]
  refine add_pos_of_nonneg_of_pos (hp p _ hp0) (mul_pos hε ?_)
  refine sum_pos' (fun t _ => mul_self_nonneg _) ⟨m, mem_range.mpr hm, ?_⟩
  simp [basis_apply, span_zero hx (l := m) (by simp)]

/-- The square sum of two past combinations. -/
theorem diagonal_past {n k : ℕ} (hk : k < n) {x : ℕ → ℝ}
    (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) (y : ℕ → ℝ) :
    ∑ t ∈ range n, x t * y t = ∑ t ∈ range (k + 1), x t * y t := by
  symm
  refine sum_subset (range_subset_range.mpr hk) fun t _ ht => ?_
  rw [span_zero hx (l := t) (by simpa [Nat.lt_succ_iff] using ht), zero_mul]

/-- The centred reading of a formal combination. -/
def observe (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (p : Window) (a n : ℕ)
    (x : ℕ → ℝ) : SpinConfiguration N → ℂ :=
  word i j ν p (combine a n x)

/-- The chain of the steps after `a` with the gap `h + 7`. -/
theorem exists_chain (hr : IsReflectionPositiveState ν.toMeasure) (hp : Positive i j ν)
    (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Single i j ν μ) (hh : Hilbert i j ν)
    (hm : Moderate i j ν) :
    ∃ C α : ℝ, 0 < α ∧ 1 ≤ C ∧ ∀ (p : Window) (a n h : ℕ) (ε : ℝ),
      IsSource p (2 ^ a / 1000) → 0 < ε → C ≤ 2 ^ (h + 2) →
      (n:ℝ) ^ 2 / ε * (((2:ℝ) ^ (h + 2))⁻¹) ^ α ≤ 1 →
      Chain n (h + 7) C ε (regular i j ν p a n ε) basis (fun t => μ (a + t)) (fun t => e (a + t))
        (fun x t => against i j ν (observe i j ν p a n x) (wave (a + t)))
        (fun x t => Radial.flux (signal i j ν (observe i j ν p a n x)) (a + t))
        (fun x t => Radial.flux (own ν (observe i j ν p a n x)) (a + t))
        (fun k x => max 0 (sixfold ν (observe i j ν p a n x) (2 ^ (a + k + h + 5)))) := by
  obtain ⟨Ct, hCt, ht⟩ := ht
  obtain ⟨Cs, hCs, hs⟩ := hs
  obtain ⟨K, hm⟩ := hm
  obtain ⟨Ch, α, hα, hCh, hh⟩ := hh (max K 0)
  refine ⟨Ct + Cs + 2 * Ch, α, hα, by linarith, fun p a n h ε hS hε hCq hgap => ?_⟩
  have hstep (l : ℕ) (hl : a ≤ l) := hm p a l hS hl
  have hsource (k : ℕ) : 2 ^ a / 1000 ≤ 2 ^ (a + k + h + 3) :=
    (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsup {k : ℕ} (hk : k < n) {x : ℕ → ℝ}
      (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) :
      (combine a n x).support ⊆ box (2 ^ (a + k + 3)) := by
    classical
    rw [combine_past a hk hx]
    refine Finsupp.support_finsetSum.trans (biUnion_subset.mpr fun t ht => ?_)
    refine Finsupp.support_smul.trans ((hstep _ (by omega)).1.trans (box_mono ?_))
    exact Nat.pow_le_pow_right (by norm_num) (by have := mem_range.mp ht; omega)
  have hW {k : ℕ} (hk : k < n) {x : ℕ → ℝ}
      (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) :
      IsLocal i j (observe i j ν p a n x) (2 ^ (a + k + h + 3)) :=
    word_local p _ (hS.mono (hsource k)).support
      ((hsup hk hx).trans (box_mono (Nat.pow_le_pow_right (by norm_num) (by omega))))
  have hsix {k : ℕ} (hk : k < n) {x : ℕ → ℝ}
      (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) :
      0 ≤ sixfold ν (observe i j ν p a n x) (2 ^ (a + k + h + 5)) := by
    refine sixfold_nonneg (i := i) (j := j) hr (hW hk hx) ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT {k : ℕ} (hk : k < n) {x : ℕ → ℝ}
      (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) (l : ℕ) (hl : k + (h + 7) ≤ l) :=
    ht _ (a + k + h + 3) (hW hk hx) (a + l) (by omega)
  have hB {k : ℕ} (x : ℕ → ℝ) (c : ℝ) (hc0 : 0 ≤ c) :
      Ct * sixfold ν (observe i j ν p a n x) (2 ^ (a + k + h + 5)) * c ≤
        (Ct + Cs + 2 * Ch) * max 0 (sixfold ν (observe i j ν p a n x) (2 ^ (a + k + h + 5))) * c := by
    refine mul_le_mul_of_nonneg_right ?_ hc0
    refine (mul_le_mul_of_nonneg_left (le_max_right 0 _) hCt).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _)
  refine ⟨by linarith, hε.le, fun t => (hc.error _).trans (hc.left _), fun t => hc.error _,
    ⟨fun x y => ?_⟩, fun m hm x hx => regular_pos hp hS.nonneg a hm hε hx, ?_, ?_,
    fun k x => le_max_left _ _, ?_, ?_, ?_, ?_, ?_, fun t _ => hc.left _, fun t _ => hc.right _⟩
  · -- symmetry
    rw [regular_apply, regular_apply, defect_comm]
    simp only [mul_comm]
  · -- one step
    intro t htn
    rw [regular_apply, combine_basis a htn]
    have h1 := (hs p a hS).1 (a + t) (by omega)
    have h2 : ∑ l ∈ range n, basis t l * basis t l = 1 := by
      rw [sum_eq_single t] <;> simp +contextual [basis_apply, htn]
    rw [h2, mul_one]
    have := (hc.error (a + t)).trans (hc.left (a + t))
    nlinarith
  · -- the reading of a later step
    intro k t hkt htn x hx
    rw [regular_apply, combine_basis a htn]
    have h2 : ∑ l ∈ range n, x l * basis t l = 0 := by
      refine sum_eq_zero fun l _ => ?_
      rw [basis_apply]
      split_ifs with hl
      · rw [hl, span_zero hx (l := t) (by simpa using hkt), zero_mul]
      · rw [mul_zero]
    rw [h2, mul_zero, add_zero, observe, against_word, against_word, step, sub_eq_add_neg,
      defect_comm, defect_add, ← neg_one_smul ℝ (wave (a + t)), defect_smul, defect_comm,
      defect_comm i j ν p (wave (a + t))]
    ring_nf
  · -- the trace
    intro k hk f hf hu
    have hq : ((2 ^ (a + k + h + 5) : ℕ) : ℝ) = 2 ^ (a + k + h + 5) := by push_cast; rfl
    have hsum (x : ℕ → ℝ) (hx : x ∈ Submodule.span ℝ (basis '' Set.Iic k)) :
        ∑ t ∈ range (k + 1), x t • step (a + t) = combine a n x := (combine_past a hk hx).symm
    have h1 := hh p (2 ^ (a + k + 3)) (k + 1) (k + 1) (a + k + h + 5) (fun t => step (a + t)) f ε
      Nat.one_le_two_pow (hS.mono ((Nat.div_le_self _ _).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))) hε ?_ ?_ ?_
    · calc _ = ∑ t ∈ range (k + 1), sixfold ν (word i j ν p
            (∑ s ∈ range (k + 1), f t s • step (a + s))) (2 ^ (a + k + h + 5)) := by
            refine sum_congr rfl fun t ht => ?_
            have ht := Nat.lt_succ_iff.mp (mem_range.mp ht)
            rw [max_eq_right (hsix hk (hf t ht)), hsum _ (hf t ht), observe]
        _ ≤ _ := h1
        _ ≤ Ch * (1 + 1) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_trans ?_ hgap)) (by linarith)
            have he : (((2 ^ (a + k + 3) : ℕ) : ℝ) / 2 ^ (a + k + h + 5)) = ((2:ℝ) ^ (h + 2))⁻¹ := by
              push_cast
              rw [show a + k + h + 5 = (a + k + 3) + (h + 2) by ring, pow_add _ (a + k + 3)]
              field_simp
            rw [he]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine div_le_div_of_nonneg_right ?_ hε.le
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2
        _ ≤ _ := by linarith
    · -- the gap
      push_cast
      calc Ch * 2 ^ (a + k + 3) ≤ 2 ^ (h + 2) * 2 ^ (a + k + 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 ^ (a + k + h + 5) := by rw [← pow_add]; congr 1; ring
    · -- the size of the steps
      intro t htk
      obtain ⟨h1, h2, h3⟩ := hstep (a + t) (by omega)
      refine ⟨h1.trans (box_mono (Nat.pow_le_pow_right (by norm_num) (by omega))), ?_,
        h3.trans (le_max_left _ _)⟩
      refine h2.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · -- orthonormality
      intro s hs' t ht'
      have hs' := Nat.lt_succ_iff.mp hs'
      have ht' := Nat.lt_succ_iff.mp ht'
      rw [hsum _ (hf s hs'), hsum _ (hf t ht'), ← diagonal_past hk (hf s hs')]
      exact hu s hs' t ht'
  · -- the own flux
    intro k hk x hx l hl _
    obtain ⟨h1, h2, _⟩ := hT hk hx l hl
    have h3 := hB (k := k) x 1 zero_le_one
    rw [mul_one, mul_one] at h3
    exact ⟨h1, h2.trans h3⟩
  · -- the reading of a window
    intro k hk x hx l hl _
    exact (hT hk hx l hl).2.2.2.2.trans (hB x _ (hc.error _))
  · intro k hk x hx l hl _
    exact (hT hk hx l hl).2.2.1
  · intro k hk x hx l hl _
    obtain ⟨_, _, h3, h4, _⟩ := hT hk hx l hl
    exact h4.trans (mul_le_mul_of_nonneg_left (hc.drop _) (sub_nonneg.mpr h3))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
