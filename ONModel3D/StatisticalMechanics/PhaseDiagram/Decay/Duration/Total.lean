module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Core

/-! The sum over all choices of labels, and the time of the first arm at one scale,
summable/duration.md (1) before the constants are collected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j m : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {k l : ℕ} {r C Ξ : ℝ} {I V Q : Finset Site} {X : ℕ → ℝ}

theorem moment_le (hpos : Positive i j ν) (hx : RootExchange i j ν) (hi : RootInterlacing i j ν)
    (hb : RowBound i j ν) (hg : GroupExtraction i j ν) (ht : IsTranslationInvariant ν)
    (hW : 0 ≤ W) (h1 : two i j ν (unit 0) W = 1) (hk : 2 ≤ k) (hl : 1 ≤ l)
    (hr : 0 < r) (hC : 0 ≤ C) (hY : ∀ y ∈ I, r * two i j ν (unit 0) (unit y) ≤ C)
    (hO : ∀ x ∈ I, two i j ν (unit x) W ≤ C) (hA : 0 < arm i j ν W k)
    (hB : 0 < arm i j ν W (k - 1)) (hQ : ∀ x ∈ I, ∀ w ∈ V, x + w ∈ Q)
    (hX : ∀ e ≤ 2, 0 < X e)
    (h : ∀ e ≤ 2, ∫ σ, ‖∑ x ∈ Q, coord i j (σ x) ^ e‖ ^ (2 * l) ∂ν.toMeasure ≤ X e ^ (2 * l))
    (hΞ0 : 0 ≤ Ξ)
    (hΞ : ∀ (S T : Finset (Leg l)) (n : ℕ), n ≤ k → S.card + n = 2 * l → T.card + n = 2 * l →
      r⁻¹ ^ n * ∏ a, X (degree S T a) ≤ Ξ) :
    (V.card : ℝ) * moment i j ν W k l I ≤
      2 ^ (k + 2 * l) * (2 ^ (k + 2 * l) * (headCost i j ν W k C * ((2 * l : ℝ) ^ 2 * C + 1) ^ k *
        (2 ^ (2 * l) * ((I.card + k * ∑ y ∈ I, r * visit i j ν W k y) * Ξ)))) := by
  set H := headCost i j ν W k C * ((2 * l : ℝ) ^ 2 * C + 1) ^ k
  set Z := (I.card + k * ∑ y ∈ I, r * visit i j ν W k y) * Ξ
  have hH : 0 ≤ H := by unfold H headCost; positivity
  have hvis (y : Site) : 0 ≤ r * visit i j ν W k y := by
    refine mul_nonneg hr.le (div_nonneg (hpos _ _
      (fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg 0) fun v hv => ?_)
      (mul_nonneg (Nat.cast_nonneg _) hA.le))
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg y
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hW
  have hZ : 0 ≤ Z := mul_nonneg (add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun y _ => hvis y))) hΞ0
  let F := Finset.powersetCard k (Finset.univ : Finset (Fin k ⊕ Leg l))
  let G := fun (J : Finset (Fin k ⊕ Leg l)) (p : Atom l → Site) =>
    windowed i j ν (Multiset.replicate k (unit 0))
        (minus J.toRight p + Multiset.replicate (k - J.toRight.card) W) *
      windowed i j ν (plus Finset.univ p) (Multiset.replicate J.toRight.card W + minus J.toRightᶜ p)
  have hcJ {J : Finset (Fin k ⊕ Leg l)} (hJ : J ∈ F) : J.toRight.card ≤ k := by
    have := Finset.card_toLeft_add_card_toRight (u := J)
    rw [(Finset.mem_powersetCard.mp hJ).2] at this
    omega
  have hJ (J) (hJ : J ∈ F) :
      (V.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I), G J p ≤
        H * (2 ^ (2 * l) * Z) := by
    have hs : ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I), G J p ≤
        ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I), H *
          ∑ T ∈ Finset.powersetCard (J.toRightᶜ : Finset (Leg l)).card Finset.univ,
            (r⁻¹ ^ J.toRight.card *
              ((1 + ∑ t ∈ J.toRight, r * visit i j ν W k (p (.inr t.1))) *
                rest i j ν T J.toRightᶜ p)) :=
      Finset.sum_le_sum fun p hp => choice_le hpos hx hi hb hW h1 hk hr hC hY hO hA hB
        (Fintype.mem_piFinset.mp hp) J.toRight (hcJ hJ)
    refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum (s := Finset.powersetCard _ _)]
    refine mul_le_mul_of_nonneg_left ?_ hH
    refine (Finset.sum_le_card_nsmul _ _ Z fun T hT => position_sum_le hpos ht hl hr hW hA hQ hX h hΞ
      J.toRight T (hcJ hJ) (Finset.mem_powersetCard.mp hT).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hZ
    have hc := (Finset.card_le_card (Finset.subset_univ (Finset.powersetCard
      (J.toRightᶜ : Finset (Leg l)).card (Finset.univ : Finset (Leg l))))).trans_eq
      (by rw [Finset.card_univ, Fintype.card_finset]; simp [mul_comm] :
        _ = 2 ^ (2 * l))
    exact_mod_cast hc
  rw [moment_eq]
  calc
    _ ≤ (V.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I),
        2 ^ (k + 2 * l) * ∑ J ∈ F, G J p :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => group_le hg hW p) (Nat.cast_nonneg _)
    _ = 2 ^ (k + 2 * l) * ∑ J ∈ F, (V.card : ℝ) *
        ∑ p ∈ Fintype.piFinset (fun _ : Atom l => I), G J p := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum (s := F)]
    _ ≤ 2 ^ (k + 2 * l) * (2 ^ (k + 2 * l) * (H * (2 ^ (2 * l) * Z))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_card_nsmul F _ _ hJ).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hc := (Finset.card_le_card (Finset.subset_univ F)).trans_eq
        (by rw [Finset.card_univ, Fintype.card_finset]; simp [mul_comm] : _ = 2 ^ (k + 2 * l))
      exact_mod_cast hc

/-- The cut bound for the unit weight on a finite set. -/
theorem stay_le (hc : CutBound i j m ν) (hW : 0 ≤ W) (hk : 1 ≤ k) (hA : 0 < arm i j ν W k)
    (I : Finset Site) :
    (∑ x ∈ I, stay i j m ν W k x) ^ (2 * l) ≤
      (2 * l).factorial / arm i j ν W k * moment i j ν W k l I := by
  classical
  let a : Window := ∑ x ∈ I, unit x
  have ha {M : Type} [AddCommMonoid M] (f : Site → ℝ → M) (h0 : ∀ x, f x 0 = 0)
      (hadd : ∀ x s t, f x (s + t) = f x s + f x t) : a.sum f = ∑ x ∈ I, f x 1 := by
    rw [← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (h0 x)
  have h := hc W a k l hW (Finset.sum_nonneg fun x _ => unit_nonneg x) hk hA
  rw [ha _ (by simp) (by intros; ring)] at h
  have hd (σ : SpinConfiguration N) : (a.sum fun x t => (t : ℂ) * coord i j (σ x) ^ 2) =
      ∑ x ∈ I, coord i j (σ x) ^ 2 := by
    rw [ha (fun x t => (t : ℂ) * coord i j (σ x) ^ 2) (by simp) (by intros; push_cast; ring)]
    simp
  simpa only [one_mul, hd, moment] using h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
