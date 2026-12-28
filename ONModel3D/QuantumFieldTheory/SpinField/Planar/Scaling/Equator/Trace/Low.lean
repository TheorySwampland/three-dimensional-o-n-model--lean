module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! From a low-energy covariance estimate to an actual finite-band
test vector. The construction projects on the heat-damped vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Band

variable (b : Band) (L : ℝ)

def part (i : Fin b.n) := if b.energy i ≤ L then Real.exp (-b.energy i) else 0

def low := ∑ i, b.part L i * b.vacuum i ^ 2

theorem part_nonneg (i : Fin b.n) : 0 ≤ b.part L i := by
  unfold part
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem part_le (i : Fin b.n) : b.part L i ≤ 1 := by
  unfold part
  split
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b.positive i))
  · exact zero_le_one

theorem low_nonneg : 0 ≤ b.low L :=
  Finset.sum_nonneg fun i _ => mul_nonneg (b.part_nonneg L i) (sq_nonneg _)

theorem vector {C y : ℝ} (hC : 0 ≤ C) (hy : y ^ 2 ≤ C * b.low L) :
    ∃ v : Fin b.n → ℝ, (∑ i, v i ^ 2) ≤ C ∧
      (∀ i, L < b.energy i → v i = 0) ∧ b.read v = y := by
  rcases (b.low_nonneg L).eq_or_lt with hz | hp
  · rw [← hz, mul_zero] at hy
    have he := sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg y))
    exact ⟨0, by simpa using hC, fun _ _ => rfl, by simp [read, he]⟩
  let c := y / b.low L
  refine ⟨fun i => c * (b.part L i * b.vacuum i), ?_, ?_, ?_⟩
  · calc
      _ ≤ c ^ 2 * b.low L := by
        rw [low, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [mul_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by rw [sq]; exact mul_le_of_le_one_right (b.part_nonneg L i) (b.part_le L i)) (sq_nonneg _)) (sq_nonneg _)
      _ = y ^ 2 / b.low L := by dsimp only [c]; field_simp
      _ ≤ C := (div_le_iff₀ hp).mpr hy
  · intro i hi
    simp [part, not_le.mpr hi]
  · rw [read]
    refine Eq.trans ?_ (div_mul_cancel₀ y hp.ne')
    rw [low, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [c, low]
    ring

theorem approximate {C x ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hx : x ^ 2 ≤ C * b.low L + ε ^ 2) :
    ∃ v : Fin b.n → ℝ, (∑ i, v i ^ 2) ≤ C ∧
      (∀ i, L < b.energy i → v i = 0) ∧ |x - b.read v| ≤ ε := by
  have h : ∃ y : ℝ, y ^ 2 ≤ C * b.low L ∧ |x - y| ≤ ε := by
    by_cases hl : |x| ≤ ε
    · exact ⟨0, by simpa using mul_nonneg hC (b.low_nonneg L), by simpa using hl⟩
    rcases lt_or_gt_of_ne (show x ≠ 0 from fun e => hl (by simp [e, hε.le])) with hn | hp
    · rw [abs_of_neg hn] at hl
      exact ⟨x + ε, by nlinarith [mul_le_mul_of_nonneg_left (lt_of_not_ge hl).le hε.le],
        by rw [abs_le]; constructor <;> linarith⟩
    · rw [abs_of_pos hp] at hl
      exact ⟨x - ε, by nlinarith [mul_le_mul_of_nonneg_left (lt_of_not_ge hl).le hε.le],
        by rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨y, hy, hy'⟩ := h
  obtain ⟨v, hv, hL, he⟩ := b.vector L hC hy
  exact ⟨v, hv, hL, he.symm ▸ hy'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Band
end
