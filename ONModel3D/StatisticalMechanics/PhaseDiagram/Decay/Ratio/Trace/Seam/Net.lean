module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Side

/-! The table of one side of a seam has the signs of net charge one or two, or vanishes
on the words of that charge, according to the number of its background labels,
plateau/seamfield.md (2) and traceaxis/pole.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MvPolynomial Product
open Duration (Window)
open StatisticalMechanics.LeeYang (mean)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ+} {i j : Fin N} {H : (I → Spin N) → ℝ}
  {hij : i ≠ j} {ρ : Site → I} {c : ℝ} {P M : Multiset I} {S : Set Site}

/-- The charge of a letter. -/
abbrev sign (l : Site × Bool) : ℤ := if l.2 then -1 else 1

/-- The labels of a monomial. -/
theorem exists_labels (i j : Fin N) (ρ : Site → I) (m : (Site × Bool) →₀ ℕ) :
    ∃ A B : Multiset I, (A.card : ℤ) - B.card = Finsupp.weight sign m ∧
      ∀ σ : I → Spin N, observe i j (σ ∘ ρ) (monomial m 1) =
        labels i j (points A) (points B) σ := by
  have hv (x : I) (σ : I → Spin N) : value i j (Pi.single x 1) σ = coord i j (σ x) := by
    rw [value, Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => by
      rw [Pi.single_eq_of_ne hy, Complex.ofReal_zero, zero_mul], Pi.single_eq_same,
      Complex.ofReal_one, one_mul]
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp, fun σ => by simp [labels, points]⟩
  | add m n hm hn =>
    obtain ⟨A, B, h1, h2⟩ := hm
    obtain ⟨A', B', h3, h4⟩ := hn
    refine ⟨A + A', B + B', by
      rw [map_add, ← h1, ← h3, Multiset.card_add, Multiset.card_add]; push_cast; ring, fun σ => ?_⟩
    rw [show (monomial (m + n) 1 : Word) = monomial m 1 * monomial n 1 by simp,
      map_mul, h2, h4]
    simp only [labels, points, Multiset.map_add, Multiset.prod_add]
    ring
  | single l k =>
    have hm (σ : I → Spin N) : observe i j (σ ∘ ρ) (monomial (Finsupp.single l k) 1) =
        letter i j (σ ∘ ρ) l ^ k := by
      rw [show (monomial (Finsupp.single l k) 1 : Word) = X l ^ k from (X_pow_eq_monomial).symm,
        map_pow, observe, aeval_X]
    obtain ⟨x, _ | _⟩ := l
    · refine ⟨Multiset.replicate k (ρ x), 0, by simp [Finsupp.weight_single], fun σ => ?_⟩
      rw [hm]
      simp [labels, points, hv, letter]
    · refine ⟨0, Multiset.replicate k (ρ x), by simp [Finsupp.weight_single], fun σ => ?_⟩
      rw [hm]
      simp [labels, points, hv, letter]

/-- A word of the wrong charge has a zero reading. -/
theorem IsTurned.read_zero (h : IsTurned hij H) {n : ℤ} {W : Word}
    (hW : IsWeightedHomogeneous sign W n) (hn : (M.card : ℤ) ≠ P.card + n) :
    read (sided i j H ρ c (points P) (points M)) W = 0 := by
  rw [read_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨A, B, h1, h2⟩ := exists_labels i j ρ m
  rw [hW (mem_support_iff.mp hm)] at h1
  have hc : (points A + points P).card ≠ (points B + points M).card := by
    simp only [points, Multiset.card_add, Multiset.card_map]
    omega
  have hz := h.zero hc
  have he : sided i j H ρ c (points P) (points M) m =
      c * moment i j H (points A + points P) (points B + points M) := by
    refine congrArg (fun F => c * mean H F) (funext fun σ => congrArg Complex.re ?_)
    rw [h2]
    simp only [labels, Multiset.map_add, Multiset.prod_add]
    ring
  rw [he, hz, mul_zero, mul_zero]

variable [Nonempty I]

/-- The signs of net charge one. -/
theorem IsSystem.net (h : IsSystem hij H) (hc : 0 < c) (hn : M.card = P.card + 1) (S : Set Site) :
    IsNet S (sided i j H ρ c (points P) (points M)) := by
  have hpos (x : Site) : 0 < read (sided i j H ρ c (points P) (points M)) (X (x, false)) :=
    h.site_pos hc hn x
  have hw := read_word (i := i) (j := j) (ρ := ρ) (c := c) (P := points P) (M := points M)
    h.turned.continuous
  have hP := points_nonneg P
  have hM := points_nonneg M
  have hn' : (points M).card = (points P).card + 1 := by simp [points, hn]
  set A := sided i j H ρ c (points P) (points M)
  generalize points P = P' at hw hP hn'
  generalize points M = M' at hw hM hn'
  induction P' using Quotient.inductionOn with | _ P'
  induction M' using Quotient.inductionOn with | _ M'
  have hs (p q D : Window) (hp : 0 ≤ p) (hq : 0 ≤ q) :
      level A p D 2 * level A p D 0 ≤ level A p D 1 ^ 2 ∧
        tilt A p q D 0 * (tilt A p q D 2 * level A p D 0 ^ 2 -
          2 * tilt A p q D 1 * level A p D 1 * level A p D 0 -
          tilt A p q D 0 * level A p D 2 * level A p D 0 +
          2 * tilt A p q D 0 * level A p D 1 ^ 2) ≤ 0 := by
    have hh := net_sign (p := carry ρ p) (q := carry ρ q) h.admits h.turned (carry_nonneg ρ hp)
      hP hM (carry_nonneg ρ hq) (carry ρ D) hn'
    have l0 : level A p D 0 = c * grown i j H (carry ρ p) (carry ρ D) P' M' 1 0 := by
      have := hw p 0 D 1 0 0
      simp only [pow_zero, pow_one, mul_one] at this
      exact this
    have l1 : level A p D 1 = c * grown i j H (carry ρ p) (carry ρ D) P' M' 2 1 / 2 := by
      have := hw p 0 D 2 0 1
      simp only [pow_zero, pow_one, mul_one] at this
      exact congrArg (· / 2) this
    have l2 : level A p D 2 = c * grown i j H (carry ρ p) (carry ρ D) P' M' 3 2 / 6 := by
      have := hw p 0 D 3 0 2
      simp only [pow_zero, mul_one] at this
      exact congrArg (· / 6) this
    have t0 : tilt A p q D 0 = c * grown i j H (carry ρ p) (carry ρ D) (carry ρ q :: P') M' 0 0 := by
      have := hw p q D 0 1 0
      simp only [pow_zero, pow_one, one_mul] at this
      exact this
    have t1 : tilt A p q D 1 = c * grown i j H (carry ρ p) (carry ρ D) (carry ρ q :: P') M' 1 1 := by
      have := hw p q D 1 1 1
      simp only [pow_one] at this
      exact this
    have t2 : tilt A p q D 2 =
        c * grown i j H (carry ρ p) (carry ρ D) (carry ρ q :: P') M' 2 2 / 2 := by
      have := hw p q D 2 1 2
      simp only [pow_one] at this
      exact congrArg (· / 2) this
    norm_num [Nat.factorial] at hh
    obtain ⟨h1, h2⟩ := hh
    rw [l0, l1, l2, t0, t1, t2]
    constructor
    · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
      linarith only [this]
    · have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hc.le 4) h2
      linarith only [this]
  refine ⟨fun x _ => hpos x, fun p D hp _ _ => (hs p 0 D hp le_rfl).1, fun p q D hp hq _ _ _ => ?_⟩
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : leg (0 : Window) = 0 := by simp [leg]
    simp [tilt, h0]
  · have ht : 0 < tilt A p q D 0 := by
      change 0 < read A (leg q)
      rw [read_leg]
      exact Finset.sum_pos (fun x hx => mul_pos ((hq x).lt_of_ne' (Finsupp.mem_support_iff.mp hx))
        (hpos x)) (Finsupp.support_nonempty_iff.mpr hq0)
    exact nonpos_of_mul_nonpos_right (hs p q D hp hq).2 ht

/-- The signs of net charge two. -/
theorem IsSystem.pair (h : IsSystem hij H) (hc : 0 < c) (P M : Multiset I) (S : Set Site) :
    IsPair S (sided i j H ρ c (points P) (points M)) := by
  have hw := read_word (i := i) (j := j) (ρ := ρ) (c := c) (P := points P) (M := points M)
    h.turned.continuous
  have hp (f g : Window) : read (sided i j H ρ c (points P) (points M)) (leg f * leg g) =
      c * moment i j H (carry ρ f ::ₘ carry ρ g ::ₘ points P) (points M) := by
    have := hw f g 0 1 1 0
    simp only [pow_one, pow_zero, mul_one, Multiset.replicate_zero, zero_add,
      Multiset.replicate_one, Multiset.singleton_add] at this
    exact this
  by_cases hn : M.card = P.card + 2
  · constructor
    · intro f g hf hg _ _
      have he : leg f * leg g = ∑ x ∈ f.support, ∑ y ∈ g.support,
          C (f x * g y) * (leg (Finsupp.single x 1) * leg (Finsupp.single y 1)) := by
        have hl (w : Window) : leg w = ∑ x ∈ w.support, C (w x) * leg (Finsupp.single x 1) := by
          simp only [leg_single]
          rfl
        rw [hl f, hl g, Finset.sum_mul_sum]
        simp only [C_mul]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [he, map_sum]
      refine Finset.sum_nonneg fun x _ => ?_
      rw [map_sum]
      refine Finset.sum_nonneg fun y _ => ?_
      rw [read_C_mul, hp, carry_single, carry_single]
      refine mul_nonneg (mul_nonneg (hf x) (hg y)) (mul_nonneg hc.le ?_)
      have := h.positive (ρ x ::ₘ ρ y ::ₘ P) M (by simp [hn])
      rw [Multiset.map_cons, Multiset.map_cons] at this
      exact this.le
    · intro f g hg _ _
      have hP := points_nonneg P
      have hM := points_nonneg M
      have hn' : (points M).card = (points P).card + 2 := by simp [points, hn]
      rw [sq, sq, hp, hp, hp]
      generalize points P = P' at hP hn' ⊢
      generalize points M = M' at hM hn' ⊢
      induction P' using Quotient.inductionOn with | _ P'
      induction M' using Quotient.inductionOn with | _ M'
      have hs := pair_sign h.admits h.turned (carry_nonneg ρ hg) hP hM (carry ρ f) hn'
      have hx : moment i j H (carry ρ g :: carry ρ f :: P' : List _) M' =
          moment i j H (carry ρ f :: carry ρ g :: P' : List _) M' := by
        rw [Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)]
      rw [hx] at hs
      have := mul_le_mul_of_nonneg_left hs (sq_nonneg c)
      change c * moment i j H (carry ρ f :: carry ρ f :: P' : List _) M' *
        (c * moment i j H (carry ρ g :: carry ρ g :: P' : List _) M') ≤
          (c * moment i j H (carry ρ f :: carry ρ g :: P' : List _) M') ^ 2
      linarith only [this]
  · have hz (f g : Window) :
        read (sided i j H ρ c (points P) (points M)) (leg f * leg g) = 0 := by
      rw [hp, h.turned.zero (by simp only [points, Multiset.card_cons, Multiset.card_map]; omega),
        mul_zero]
    exact ⟨fun f g _ _ _ _ => (hz f g).ge, fun f g _ _ _ => by
      rw [sq (leg f), hz, zero_mul]
      exact sq_nonneg _⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
