module

public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Selection
public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Piece

/-! The initial piece for the chessboard, neutrality/tile.md (2).
Each of the two cut estimates costs a surface factor. The period threshold
may depend on the temperature and radius, whereas the prefactor depends
only on the temperature upper bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open Filter MeasureTheory

variable {N : ℕ+} {i j : Fin N} {β B : ℝ} {R : ℕ}

theorem box_piece (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hd : β ∈ divergenceSet N) (hB : β ≤ B) (hR : 1 ≤ R) :
    ∀ᶠ k : ℕ in atTop, ∃ P : Board.Piece k R, Board.Inside P ∧
      1 ≤ (22464 * 1404 * B ^ 2 * Real.exp 2) * (R : ℝ) ^ 4 * Board.average β i j P := by
  have hb := hd.1.trans_le hB
  obtain ⟨y, hy⟩ := periodic hN hd hB hR
  filter_upwards [hy, eventually_ge_atTop (4 * R)] with k hk hk'
  have hsize : 4 * R ≤ 2 ^ (k+2) :=
    le_trans (show 4 * R ≤ k+2 by omega) Nat.lt_two_pow_self.le
  obtain ⟨z, hz, he⟩ := select hij hd.1.le hB hR hk.1
  obtain ⟨P, hp, hmean⟩ := realize β i j hR hsize hz
  refine ⟨P, hp, hk.2.trans ?_⟩
  rw [hmean]
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 22464 * B * Real.exp 2 * (R : ℝ) ^ 2)).trans_eq ?_
  ring

theorem exists_piece_four (hN : 2 ≤ N.val) (hij : i ≠ j) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, β ∈ divergenceSet N → β ≤ B →
      ∀ r : ℕ, ∀ᶠ k : ℕ in atTop, ∃ P : Board.Piece k (2 ^ r), Board.Inside P ∧
        1 ≤ C * ((2 : ℝ) ^ r) ^ 4 * Board.average β i j P := by
  refine ⟨22464 * 1404 * B ^ 2 * Real.exp 2, by positivity, ?_⟩
  intro β hd hb r
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    box_piece hN hij hd hb (show 1 ≤ 2 ^ r from Nat.one_le_two_pow)

theorem exists_piece (hN : 2 ≤ N.val) (hij : i ≠ j) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, β ∈ divergenceSet N → β ≤ B →
      ∀ r : ℕ, ∀ᶠ k : ℕ in atTop, ∃ P : Board.Piece k (2 ^ r), Board.Inside P ∧
        1 ≤ C * ((2 : ℝ) ^ r) ^ 8 * Board.average β i j P := by
  obtain ⟨C, hC, hc⟩ := exists_piece_four hN hij hB
  refine ⟨C, hC, ?_⟩
  intro β hd hb r
  filter_upwards [hc hd hb r] with k hk
  obtain ⟨P, hp, hP⟩ := hk
  have h0 : 0 ≤ Board.average β i j P := integral_nonneg (Board.value_nonneg hd.1.le i j P)
  exact ⟨P, hp, hP.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)) hC.le)
    h0)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
