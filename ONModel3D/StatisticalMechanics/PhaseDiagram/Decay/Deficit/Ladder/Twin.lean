module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Order

/-! The orders of a table which depends on a slope, together with the change under a
change of the slope. The remainders of the third order change by the change of the slope times the
square of its size. This is used to split the slope of a report into a part with the gain and the
drift, research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open Finset Table.Partition Table.Partition.Series

variable {J : Type} [Fintype J] [DecidableEq J]

theorem abs_prod_sub_le {ι : Type} (s : Finset ι) {a b : ι → ℝ} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ t) (hb : ∀ i, |b i| ≤ t) (hab : ∀ i, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ #s * (δ * t ^ (#s - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [prod_insert hi, prod_insert hi, h1, card_insert_of_notMem hi, Nat.add_sub_cancel]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 : |∏ j ∈ s, a j| ≤ t ^ #s := by
      rw [abs_prod]
      exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ha j).trans_eq (prod_const _)
    have h3 := mul_le_mul (hab i) h2 (abs_nonneg _) hδ
    have h4 := mul_le_mul (hb i) ih (abs_nonneg _) ht
    have h5 : t * (#s * (δ * t ^ (#s-1))) = #s * (δ * t ^ #s) := by
      rcases Nat.eq_zero_or_pos #s with h | h
      · rw [h]; simp
      · obtain ⟨n,hn⟩ : ∃ n, #s = n+1 := ⟨#s-1, by omega⟩
        rw [hn, Nat.add_sub_cancel, pow_succ]; ring
    push_cast
    linarith

/-- The change of the remainder after the second order. -/
theorem parted_rest_sub (c : ℕ → ℝ) {m m' : Series J ℝ} (h0 : m ∅ = 0) (h0' : m' ∅ = 0) {M t δ : ℝ}
    (hM : 1 ≤ M) (ht : t ≤ M) (hm : ell m ≤ t) (hm' : ell m' ≤ t) (hd : ell (m - m') ≤ δ) :
    ell ((parted c m - (const (c 0) + const (c 1) * m + const (c 2 / 2) * (m * m))) -
      (parted c m' - (const (c 0) + const (c 1) * m' + const (c 2 / 2) * (m' * m')))) ≤
        partedBound c J * (Fintype.card J * M ^ Fintype.card J) * (δ * t^2) := by
  have ht0 : 0 ≤ t := (ell_nonneg m).trans hm
  have hδ0 : 0 ≤ δ := (ell_nonneg _).trans hd
  rw [ell, partedBound, sum_mul, sum_mul]
  refine sum_le_sum fun B _ => ?_
  rw [Series.sub_apply, parted_rest c h0, parted_rest c h0', ← sum_sub_distrib, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
  rw [← mul_sub, abs_mul]
  split_ifs with hk
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : (#π.parts : ℝ) ≤ Fintype.card J :=
      Nat.cast_le.mpr (π.card_parts_le_card.trans (card_le_univ B))
    have h2 := abs_prod_sub_le π.parts (a := m) (b := m') ht0 hδ0
      (fun A => (abs_le_ell m A).trans hm) (fun A => (abs_le_ell m' A).trans hm')
      fun A => (abs_le_ell (m - m') A).trans hd
    have h3 : t ^ (#π.parts - 1) ≤ M ^ Fintype.card J * t^2 := by
      have h4 : #π.parts - 1 = (#π.parts - 3) + 2 := by omega
      rw [h4, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
      refine (pow_le_pow_left₀ ht0 ht _).trans (pow_le_pow_right₀ hM ?_)
      exact (Nat.sub_le _ _).trans (π.card_parts_le_card.trans (card_le_univ B))
    calc _ ≤ (#π.parts : ℝ) * (δ * t ^ (#π.parts - 1)) := h2
      _ ≤ Fintype.card J * (δ * (M ^ Fintype.card J * t^2)) := by gcongr
      _ = _ := by ring
  · rw [abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (by positivity)

/-- Two slopes `b` and `b'` of the size `e` with the distance `δ`, and the strength of a report. -/
structure Twin (J : Type) [Fintype J] [DecidableEq J] (M : ℝ) where
  b : Series J ℝ
  b' : Series J ℝ
  θ : ℝ
  e : ℝ
  δ : ℝ
  start : b ∅ = 0
  start' : b' ∅ = 0
  size : ell b ≤ e
  size' : ell b' ≤ e
  change : ell (b - b') ≤ δ
  strength : |θ| ≤ 2
  bound : e ≤ M

theorem Twin.e_nonneg {M : ℝ} (d : Twin J M) : 0 ≤ d.e := (ell_nonneg _).trans d.size

theorem Twin.δ_nonneg {M : ℝ} (d : Twin J M) : 0 ≤ d.δ := (ell_nonneg _).trans d.change

/-- A table of the order `k` in the slope, also for changes. -/
def Smooth (M : ℝ) (k : ℕ) (F : ℝ → Series J ℝ → Series J ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ d : Twin J M, ell (F d.θ d.b) ≤ C * d.e^k ∧ ell (F d.θ d.b') ≤ C * d.e^k ∧
    d.e * ell (F d.θ d.b - F d.θ d.b') ≤ C * (d.δ * d.e^k)

variable {M : ℝ} {k l : ℕ} {F G : ℝ → Series J ℝ → Series J ℝ}

theorem Smooth.congr (hF : Smooth M k F) (h : ∀ θ b, F θ b = G θ b) : Smooth M k G := by
  rwa [show G = F from funext fun θ => funext fun b => (h θ b).symm]

theorem Smooth.add (hF : Smooth M k F) (hG : Smooth M k G) : Smooth M k fun θ b => F θ b + G θ b := by
  obtain ⟨C,hC,h⟩ := hF
  obtain ⟨C',hC',h'⟩ := hG
  refine ⟨C+C', by linarith, fun d => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h d
  obtain ⟨h1',h2',h3'⟩ := h' d
  have he := d.e_nonneg
  refine ⟨(ell_add_le _ _).trans (by linarith), (ell_add_le _ _).trans (by linarith), ?_⟩
  rw [add_sub_add_comm]
  have h4 := mul_le_mul_of_nonneg_left (ell_add_le (F d.θ d.b - F d.θ d.b')
    (G d.θ d.b - G d.θ d.b')) he
  linarith

theorem Smooth.neg (hF : Smooth M k F) : Smooth M k fun θ b => -F θ b := by
  obtain ⟨C,hC,h⟩ := hF
  refine ⟨C, hC, fun d => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h d
  refine ⟨by rwa [ell_neg], by rwa [ell_neg], ?_⟩
  rwa [neg_sub_neg, ← neg_sub, ell_neg]

theorem Smooth.sub (hF : Smooth M k F) (hG : Smooth M k G) :
    Smooth M k fun θ b => F θ b - G θ b := by simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem Smooth.mul (hF : Smooth M k F) (hG : Smooth M l G) :
    Smooth M (k+l) fun θ b => F θ b * G θ b := by
  obtain ⟨C,hC,h⟩ := hF
  obtain ⟨C',hC',h'⟩ := hG
  refine ⟨2*(C*C'), by positivity, fun d => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h d
  obtain ⟨h1',h2',h3'⟩ := h' d
  have he := d.e_nonneg
  have hδ := d.δ_nonneg
  have h0 : 0 ≤ C * C' * d.e^(k+l) := by positivity
  have hp {A B : Series J ℝ} (hA : ell A ≤ C * d.e^k) (hB : ell B ≤ C' * d.e^l) :
      ell (A * B) ≤ 2*(C*C') * d.e^(k+l) := by
    refine (ell_mul_le _ _).trans ((mul_le_mul hA hB (ell_nonneg _) (by positivity)).trans ?_)
    calc C * d.e^k * (C' * d.e^l) = C * C' * d.e^(k+l) := by rw [pow_add]; ring
      _ ≤ _ := by linarith
  refine ⟨hp h1 h1', hp h2 h2', ?_⟩
  have h4 : F d.θ d.b * G d.θ d.b - F d.θ d.b' * G d.θ d.b' =
      (F d.θ d.b - F d.θ d.b') * G d.θ d.b + F d.θ d.b' * (G d.θ d.b - G d.θ d.b') := by ring
  rw [h4]
  have h5 := (ell_add_le ((F d.θ d.b - F d.θ d.b') * G d.θ d.b)
    (F d.θ d.b' * (G d.θ d.b - G d.θ d.b'))).trans (add_le_add (ell_mul_le _ _) (ell_mul_le _ _))
  have h6 := mul_le_mul h3 h1' (ell_nonneg _) (by positivity)
  have h7 := mul_le_mul h2 h3' (mul_nonneg he (ell_nonneg _)) (by positivity)
  calc _ ≤ d.e * (ell (F d.θ d.b - F d.θ d.b') * ell (G d.θ d.b) +
        ell (F d.θ d.b') * ell (G d.θ d.b - G d.θ d.b')) := mul_le_mul_of_nonneg_left h5 he
    _ ≤ C * (d.δ * d.e^k) * (C' * d.e^l) + C * d.e^k * (C' * (d.δ * d.e^l)) := by linarith
    _ = _ := by rw [pow_add]; ring

theorem Smooth.times (hF : Smooth M k F) (hG : Smooth M l G) {n : ℕ} (h : k + l = n)
    {H : ℝ → Series J ℝ → Series J ℝ} (hH : ∀ θ b, F θ b * G θ b = H θ b) : Smooth M n H :=
  h ▸ (hF.mul hG).congr hH

theorem Smooth.mono (hM : 1 ≤ M) (hkl : k ≤ l) (hF : Smooth M l F) : Smooth M k F := by
  obtain ⟨C,hC,h⟩ := hF
  refine ⟨C * M^(l-k), by positivity, fun d => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h d
  have he := d.e_nonneg
  have h4 : d.e^l ≤ M^(l-k) * d.e^k := by
    rw [← Nat.sub_add_cancel hkl, pow_add, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he d.bound _) (pow_nonneg he k)
  have h5 := mul_le_mul_of_nonneg_left h4 hC
  refine ⟨h1.trans (by linarith), h2.trans (by linarith), h3.trans ?_⟩
  have h6 := mul_le_mul_of_nonneg_left h5 d.δ_nonneg
  linarith

theorem Smooth.cut (p : Finset J → Prop) [DecidablePred p] (hF : Smooth M k F) :
    Smooth M k fun θ b => cut p (F θ b) := by
  obtain ⟨C,hC,h⟩ := hF
  refine ⟨C, hC, fun d => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h d
  refine ⟨(ell_cut_le p _).trans h1, (ell_cut_le p _).trans h2, le_trans ?_ h3⟩
  refine mul_le_mul_of_nonneg_left ?_ d.e_nonneg
  have h4 : Series.cut p (F d.θ d.b) - Series.cut p (F d.θ d.b') =
      Series.cut p (F d.θ d.b - F d.θ d.b') := by
    rw [sub_eq_add_neg, sub_eq_add_neg, cut_add, cut_neg]
  exact (congrArg ell h4).trans_le (ell_cut_le p _)

theorem smooth_const {c : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ θ, |θ| ≤ 2 → |c θ| ≤ C) :
    Smooth (J := J) M 0 fun θ _ => const (c θ) := by
  refine ⟨C, hC, fun d => ?_⟩
  simp only [ell_const, pow_zero, mul_one, sub_self, ell_zero, mul_zero]
  exact ⟨h _ d.strength, h _ d.strength, mul_nonneg hC d.δ_nonneg⟩

theorem smooth_slope : Smooth (J := J) M 1 fun _ b => b := ⟨1, zero_le_one, fun d => by
  simp only [pow_one, one_mul]
  refine ⟨d.size, d.size', ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right d.change d.e_nonneg⟩

/-- The remainder after the second order. -/
theorem smooth_parted (hM : 1 ≤ M) (c : ℕ → ℝ) (h0 : ∀ θ b, b ∅ = 0 → F θ b ∅ = 0)
    (hF : Smooth M 1 F) : Smooth M 3 fun θ b => parted c (F θ b) -
      (const (c 0) + const (c 1) * F θ b + const (c 2 / 2) * (F θ b * F θ b)) := by
  obtain ⟨C,hC,h⟩ := hF
  let N : ℝ := C * M + 1
  have hN : 1 ≤ N := by simp only [N]; nlinarith
  have hP := partedBound_nonneg (J := J) c
  let D : ℝ := partedBound c J * (N ^ Fintype.card J * C^3) +
    partedBound c J * (Fintype.card J * N ^ Fintype.card J) * (C * C^2)
  refine ⟨D, by positivity, fun d => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h d
  rw [pow_one] at h1 h2 h3
  have he := d.e_nonneg
  have hδ := d.δ_nonneg
  have h4 : C * d.e ≤ N := by
    simp only [N]; nlinarith [mul_le_mul_of_nonneg_left d.bound hC]
  have hs {b : Series J ℝ} (hb : b ∅ = 0) (hb' : ell (F d.θ b) ≤ C * d.e) :
      ell (parted c (F d.θ b) - (const (c 0) + const (c 1) * F d.θ b +
        const (c 2 / 2) * (F d.θ b * F d.θ b))) ≤ D * d.e^3 := by
    refine (parted_expand c (h0 _ b hb) hN (hb'.trans h4)).trans ?_
    have h5 := pow_le_pow_left₀ (ell_nonneg (F d.θ b)) hb' 3
    calc _ ≤ partedBound c J * (N ^ Fintype.card J * (C * d.e)^3) := by gcongr
      _ = partedBound c J * (N ^ Fintype.card J * C^3) * d.e^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨hs d.start h1, hs d.start' h2, ?_⟩
  rcases he.eq_or_lt with h5 | h5
  · rw [← h5]; simp
  have h6 : ell (F d.θ d.b - F d.θ d.b') ≤ C * d.δ := by
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) h5
    ring
  have h7 := parted_rest_sub c (h0 _ _ d.start) (h0 _ _ d.start') hN h4 h1 h2 h6
  calc _ ≤ d.e * (partedBound c J * (Fintype.card J * N ^ Fintype.card J) *
        (C * d.δ * (C * d.e)^2)) := mul_le_mul_of_nonneg_left h7 he
    _ = partedBound c J * (Fintype.card J * N ^ Fintype.card J) * (C * C^2) * (d.δ * d.e^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
