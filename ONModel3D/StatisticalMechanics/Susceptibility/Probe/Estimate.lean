module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Rate

/-! The two kernel errors in gap.md (5), reduced to the averaged
field bound in average.md (2). The sole graph-dependent factor in the
error totals is the number of vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

/-- Weighted and unweighted error estimates with a single uniform constant. -/
def Estimate (N : ℕ+) (D C : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (A : Frame N V E D) {b : V → ℝ} {ε t s : ℝ}, 0 < ε → 0 < t → t ≤ 1 → 0 < s →
    (∀ x, ε ≤ b x ∧ b x ≤ 1) → (∀ x, A.source b x ≤ 2 * s) →
    let δ := s * (t * s) ^ (6/5 : ℝ)
    (∑ x, ∑ y, b x * b y * (Real.sqrt (A.T (t • b) x y) - Real.sqrt (A.K x y))^2) ≤
      C * Fintype.card V * s * δ ∧
    ∃ R : V → V → ℝ, (∀ x y, 0 ≤ R x y) ∧
      (∀ x y, A.T (t • b) x y ^ 2 ≤ C * A.K x y ^ 2 + R x y) ∧
      (∑ x, ∑ y, R x y) ≤ C * Fintype.card V * t^2 * s^3 * δ / ε^2

theorem of_average {N : ℕ+} {D : ℝ}
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (A : Frame N V E D) (f : V → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      A.delta f ≤ C * ∑ x, (A.m f x) ^ (16 / 5 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ Estimate N D C := by
  obtain ⟨C,hC,ha⟩ := ha
  let c := C * 2^(16/5 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let M := max 8 (20 * c)
  have h8 : 8 ≤ M := le_max_left _ _
  have h20 : 20 * c ≤ M := le_max_right _ _
  have h1 : c ≤ M := by linarith only [hc,h20]
  refine ⟨M,hc.trans_le h1,?_⟩
  intro V E _ _ _ A b ε t s he ht ht1 hs hb hk
  let L := rate C (Fintype.card V) s t
  let δ := s * (t*s)^(6/5 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hp (x : V) := he.le.trans (hb x).1
  have hl (u : ℝ) (hu : 0 < u) (hut : u ≤ t) :
      (∑ x, b x * loss A b x u) ≤ L * u :=
    loss_bound A hp hs hk hC.le hu hut (ha A _ (fun x =>
      ⟨mul_nonneg hu.le (hp x), (mul_le_mul (hut.trans ht1) (hb x).2 (hp x) zero_le_one).trans_eq (one_mul _)⟩))
  have hg : (∑ x, b x * gap A b t x) ≤ L * t :=
    gap_bound A ht (fun u hu => hl u hu.1 hu.2.le)
  have hw : L * t = c * Fintype.card V * s * δ := rate_mul hs ht _ _
  refine ⟨(root_error_sum A ht hp).trans (hg.trans ?_), remainder A b t s,
    remainder_nonneg A hp ht.le hs.le, ?_, ?_⟩
  · rw [hw]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)) hs.le) hd.le
  · intro x y
    exact (T_square A hp ht hk x y).trans (add_le_add
      (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)) le_rfl)
  · refine (remainder_sum A he (fun x => (hb x).1) ht.le hs.le hk hg (hl t ht le_rfl)).trans ?_
    rw [hw]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    calc
      _ = 20 * c * Fintype.card V * t^2 * s^3 * δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 (Nat.cast_nonneg _))
          (sq_nonneg _)) (pow_nonneg hs.le _)) hd.le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
