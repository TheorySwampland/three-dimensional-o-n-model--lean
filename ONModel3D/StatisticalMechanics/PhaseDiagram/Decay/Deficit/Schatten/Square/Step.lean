module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! One step of a power of the fourth trace of a symmetric matrix, for the square function
of positive/dominance.md, with the two scalar inequalities it needs. The step `D` is
controlled by a matrix `A`, the conditional square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

/-- The remainder of second order of a power, if the step is controlled by the size `U`. -/
theorem exists_pow_le (n : ℕ) {L : ℝ} (hL : 0 ≤ L) : ∃ C, 0 ≤ C ∧ ∀ x y U V : ℝ, 0 ≤ x → 0 ≤ y →
    0 ≤ V → x ≤ U → y ≤ L * U → (y - x) ^ 2 ≤ L * U * V →
    y ^ (n+1) ≤ x ^ (n+1) + (n+1) * x ^ n * (y - x) + C * U ^ n * V := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun x y U V _ _ _ _ _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨L * C + (n+1) * L, by positivity, fun x y U V hx hy hV hU hyU hd => ?_⟩
    have hU0 := hx.trans hU
    have h1 := mul_le_mul_of_nonneg_left (h x y U V hx hy hV hU hyU hd) hy
    have h2 : y * (C * U ^ n * V) ≤ L * U * (C * U ^ n * V) :=
      mul_le_mul_of_nonneg_right hyU (by positivity)
    have h3 : (n+1) * (x ^ n * (y - x) ^ 2) ≤ (n+1) * (U ^ n * (L * U * V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hx hU n) hd (sq_nonneg _)
        (by positivity)) (by positivity)
    have h4 : y ^ (n+1+1) = y * y ^ (n+1) := pow_succ' y (n+1)
    rw [h4]
    refine h1.trans ?_
    push_cast
    have h5 : y * (x ^ (n+1) + (n+1) * x ^ n * (y - x) + C * U ^ n * V) =
        x ^ (n+1+1) + (n+1+1) * x ^ (n+1) * (y - x) + (n+1) * (x ^ n * (y - x) ^ 2) +
          y * (C * U ^ n * V) := by ring
    have h6 : (L * C + (n+1) * L) * U ^ (n+1) * V =
        L * U * (C * U ^ n * V) + (n+1) * (U ^ n * (L * U * V)) := by ring
    rw [h5, h6]
    linarith

/-- The mixed term is absorbed by a small part of the highest power. -/
theorem exists_absorb (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : ∃ C, 0 ≤ C ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    c * ((u ^ 2 + v ^ 2) ^ n * (u * v + v ^ 2)) ≤ u ^ (2*n+2) / 2 + C * v ^ (2*n+2) := by
  let K := 1 + c * 2 ^ (n+2)
  have hK : 1 ≤ K := by
    have : 0 ≤ c * 2 ^ (n+2) := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  refine ⟨c * ((K ^ 2 + 1) ^ n * (K + 1)), by positivity, fun u v hu hv => ?_⟩
  rcases le_total (K * v) u with h | h
  · have h1 : v ≤ u := by nlinarith
    have h2 : v ^ 2 ≤ u * v := by nlinarith
    have h3 : (u ^ 2 + v ^ 2) ^ n ≤ (2 * u ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have h4 : K * (u * v + v ^ 2) ≤ 2 * u ^ 2 := by nlinarith
    have h5 : c * 2 ^ (n+2) * (u * v + v ^ 2) ≤ 2 * u ^ 2 := by
      have : 0 ≤ u * v + v ^ 2 := by positivity
      linarith [show K * (u * v + v ^ 2) = (u * v + v ^ 2) +
        c * 2 ^ (n+2) * (u * v + v ^ 2) by ring]
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ u ^ (2*n) by positivity)
    have h7 : c * ((u ^ 2 + v ^ 2) ^ n * (u * v + v ^ 2)) ≤
        c * ((2 * u ^ 2) ^ n * (u * v + v ^ 2)) := by gcongr
    have h8 : u ^ (2*n) * (c * 2 ^ (n+2) * (u * v + v ^ 2)) =
        4 * (c * ((2 * u ^ 2) ^ n * (u * v + v ^ 2))) := by ring
    have h9 : u ^ (2*n) * (2 * u ^ 2) = 2 * u ^ (2*n+2) := by ring
    have h10 : 0 ≤ c * ((K ^ 2 + 1) ^ n * (K + 1)) * v ^ (2*n+2) := by positivity
    linarith
  · have h1 : u ^ 2 + v ^ 2 ≤ (K ^ 2 + 1) * v ^ 2 := by nlinarith
    have h2 : u * v + v ^ 2 ≤ (K + 1) * v ^ 2 := by nlinarith
    have h3 : c * ((u ^ 2 + v ^ 2) ^ n * (u * v + v ^ 2)) ≤
        c * (((K ^ 2 + 1) * v ^ 2) ^ n * ((K + 1) * v ^ 2)) := by gcongr
    have h4 : c * (((K ^ 2 + 1) * v ^ 2) ^ n * ((K + 1) * v ^ 2)) =
        c * ((K ^ 2 + 1) ^ n * (K + 1)) * v ^ (2*n+2) := by
      rw [mul_pow, ← pow_mul]
      ring
    have h5 : 0 ≤ u ^ (2*n+2) / 2 := by positivity
    linarith

/-- One step of a power of the fourth trace: the linear term is exact and the rest is of
second order in the step. -/
theorem exists_quartic_pow_le (n : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ (m : Type) [Fintype m] (H D A : Matrix m m ℝ), Hᵀ = H → Dᵀ = D →
      κ * trace (H * H * (D * D)) ≤ trace (H * H * A) → κ ^ 2 * quartic D ≤ trace (A * A) →
      quartic (H + D) ^ (n+1) ≤ quartic H ^ (n+1) +
        4 * (n+1) * (quartic H ^ n * trace (H * H * (H * D))) +
        C * ((quartic H + trace (A * A)) ^ n * (trace (H * H * A) + trace (A * A))) := by
  let K := 1 + κ⁻¹ + (κ ^ 2)⁻¹
  have hi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hi2 : 0 < (κ ^ 2)⁻¹ := by positivity
  have hK : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨C,hC,h⟩ := exists_pow_le n (show 0 ≤ 256 * K ^ 2 by positivity)
  refine ⟨C + 8 * (n+1) * K, by positivity, fun m _ H D A hH hD h1 h2 => ?_⟩
  have hx := quartic_nonneg hH
  have hy : 0 ≤ quartic (H + D) := quartic_nonneg (by rw [transpose_add, hH, hD])
  have hb := quartic_nonneg hD
  have ha := trace_posSemidef_mul_nonneg (posSemidef_mul_self hH) (posSemidef_mul_self hD)
  have h3 := abs_le.1 (quartic_add hH hD)
  have h4 := trace_cube_sq_le hH hD
  have h5 : trace (H * H * (D * D)) ^ 2 ≤ quartic H * quartic D :=
    trace_square_sq_le (by rw [transpose_mul, hH]) (by rw [transpose_mul, hD])
  generalize quartic (H + D) = y at *
  generalize quartic H = x at *
  generalize quartic D = b at *
  generalize trace (H * H * (D * D)) = a at *
  generalize trace (H * H * (H * D)) = l at *
  generalize trace (H * H * A) = α at *
  generalize trace (A * A) = β at *
  have hα : 0 ≤ α := (mul_nonneg hκ.le ha).trans h1
  have hβ : 0 ≤ β := (mul_nonneg (sq_nonneg κ) hb).trans h2
  have ha' : a ≤ K * α := by
    have h6 : a ≤ κ⁻¹ * α := by
      rw [inv_mul_eq_div, le_div_iff₀ hκ, mul_comm]
      exact h1
    nlinarith
  have hb' : b ≤ K * β := by
    have h6 : b ≤ (κ ^ 2)⁻¹ * β := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact h2
    nlinarith
  have hw : y - x - 4 * l ≤ 8 * K * (α + β) := by
    have := mul_nonneg hK0 hβ
    linarith [h3.2]
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hd : (y - x) ^ 2 ≤ 256 * K ^ 2 * (x + β) * (α + β) := by
    have e1 : (y - x - 4 * l) ^ 2 ≤ (8 * a + 3 * b) ^ 2 := sq_le_sq' h3.1 h3.2
    have e2 : (y - x) ^ 2 ≤ 32 * l ^ 2 + 2 * (y - x - 4 * l) ^ 2 := by
      nlinarith [sq_nonneg (y - x - 8 * l)]
    have e3 : (8 * a + 3 * b) ^ 2 ≤ 128 * a ^ 2 + 18 * b ^ 2 := by
      nlinarith [sq_nonneg (8 * a - 3 * b)]
    have e4 : x * a ≤ K ^ 2 * (x * α) := (mul_le_mul_of_nonneg_left ha' hx).trans (by
      nlinarith [mul_nonneg hx hα])
    have e5 : x * b ≤ K ^ 2 * (x * β) := (mul_le_mul_of_nonneg_left hb' hx).trans (by
      nlinarith [mul_nonneg hx hβ])
    have e6 : b ^ 2 ≤ K ^ 2 * β ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hb hb' 2
    have e7 : 0 ≤ K ^ 2 * (x * α) := by positivity
    have e8 : 0 ≤ K ^ 2 * β ^ 2 := by positivity
    have e9 : 0 ≤ K ^ 2 * (β * α) := by positivity
    have e10 : 256 * K ^ 2 * (x + β) * (α + β) = 256 * (K ^ 2 * (x * α)) +
      256 * (K ^ 2 * (x * β)) + 256 * (K ^ 2 * (β * α)) + 256 * (K ^ 2 * β ^ 2) := by ring
    linarith
  have hyU : y ≤ 256 * K ^ 2 * (x + β) := by
    have e1 : 2 * a ≤ x + b := le_of_sq_le_sq (by nlinarith [sq_nonneg (x - b)]) (by linarith)
    have e2 : 2 * l ≤ x + a := le_of_sq_le_sq (by nlinarith [sq_nonneg (x - a)]) (by linarith)
    have e3 : y ≤ 8 * x + 8 * (K * β) := by linarith [h3.2]
    have e4 : x ≤ K ^ 2 * x := by nlinarith
    have e5 : K * β ≤ K ^ 2 * β := by nlinarith
    have e6 : 0 ≤ K ^ 2 * x := by positivity
    have e7 : 0 ≤ K ^ 2 * β := by positivity
    linarith
  have h6 := h x y (x + β) (α + β) hx hy (by linarith) (by linarith) hyU hd
  have h7 : x ^ n * (y - x - 4 * l) ≤ (x + β) ^ n * (8 * K * (α + β)) :=
    (mul_le_mul_of_nonneg_left hw (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) n) (by positivity))
  have h8 := mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ n + 1 by positivity)
  linear_combination h6 + h8

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
