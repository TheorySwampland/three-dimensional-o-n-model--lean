module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! Finite endpoint sums in `non-gaussianity/returnmark/step.md`, (4) to
the first inequality of (3). The two probes may be any disjoint subcells.
All occurrences of the active vertex retain its external radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E} {q : I → ℝ}
  {u y : I} {U V D Y : Finset I} {B R G m d k A : ℝ}

/-- One application of the same-sign triangle inequality for each pair
of probe endpoints. The right side counts each terminal site at most once. -/
theorem probe_sum_le (hq : 0 ≤ q) (hU : U ⊆ D) (hV : V ⊆ D) (hd : Disjoint U V)
    (hB : 0 ≤ B)
    (hrow : ∀ b ∈ D, response g q b y ≤ B) :
    (∑ a ∈ U, ∑ b ∈ V, pairResponse g q a b y) * response g q u y ≤
      (D.card : ℝ) * B * ∑ b ∈ D, pairResponse g q u b y := by
  classical
  let P (a : I) := pairResponse g q u a y
  have hp a : 0 ≤ P a := pairResponse_nonneg g hq _ _ _
  have h₁ : (∑ a ∈ U, ∑ b ∈ V, pairResponse g q a b y) * response g q u y ≤
      ∑ a ∈ U, ∑ b ∈ V, (P a * B + P b * B) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    refine (pairResponse_triangle g hq a b u y).trans ?_
    rw [pairResponse_comm g q a u, pairResponse_comm g q b u]
    exact add_le_add (mul_le_mul_of_nonneg_left (hrow b (hV hb)) (hp a))
      (mul_le_mul_of_nonneg_left (hrow a (hU ha)) (hp b))
  have h₂ : (∑ a ∈ U, ∑ b ∈ V, (P a * B + P b * B)) =
      V.card * ((∑ a ∈ U, P a) * B) + U.card * ((∑ b ∈ V, P b) * B) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
  have h₃ : (∑ a ∈ U, P a) + (∑ b ∈ V, P b) ≤ ∑ b ∈ D, P b := by
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hU hV) fun a _ _ => hp a
  refine h₁.trans (h₂.le.trans ?_)
  calc
    _ ≤ (D.card : ℝ) * ((∑ a ∈ U, P a) * B) + D.card * ((∑ b ∈ V, P b) * B) :=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hV))
        (mul_nonneg (Finset.sum_nonneg fun a _ => hp a) hB))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hU))
          (mul_nonneg (Finset.sum_nonneg fun b _ => hp b) hB))
    _ = D.card * B * ((∑ a ∈ U, P a) + ∑ b ∈ V, P b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg (Nat.cast_nonneg _) hB)

/-- Summed single-time mark. The factor one half is the XY normalization
of `clock/active.md`, (2). -/
def markMass (g : Graph I E) (q : I → ℝ) (u : I) (D Y : Finset I) : ℝ :=
  ∑ b ∈ D, ∑ y ∈ Y, pairResponse g q u b y / 2

theorem markMass_nonneg (g : Graph I E) (hq : 0 ≤ q) (u : I) (D Y : Finset I) :
    0 ≤ markMass g q u D Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (pairResponse_nonneg g hq _ _ _) zero_le_two

theorem twice_markMass (g : Graph I E) (q : I → ℝ) (u : I) (D Y : Finset I) :
    2 * markMass g q u D Y = ∑ y ∈ Y, ∑ b ∈ D, pairResponse g q u b y := by
  rw [markMass, Finset.sum_comm]
  simp only [Finset.mul_sum, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Sum the forward probes before selecting the actual endpoint. No positive
lower bound on the response of the cell at the active site is needed.
Here `R` is the volume scale `s³`, `G` the axis two-point function and `m`
the time scale. -/
theorem first_of_probe (hq : 0 ≤ q) (hU : U ⊆ D) (hV : V ⊆ D) (hd : Disjoint U V)
    (hR : 0 < R) (hG : 0 < G) (hA : 0 < A) (hd' : 0 ≤ d)
    (hcard : (D.card : ℝ) ≤ R)
    (hmin : ∀ y ∈ Y, d * (∑ b ∈ D, response g q u b) ≤ R * response g q u y)
    (hrow : ∀ y ∈ Y, ∀ b ∈ D, response g q b y ≤ A * G)
    (hprobe : k * R ^ 2 * G * m ≤ ∑ y ∈ Y, ∑ a ∈ U, ∑ b ∈ V, pairResponse g q a b y) :
    d * k / (2 * A) * m * (∑ b ∈ D, response g q u b) ≤ markMass g q u D Y := by
  let H := ∑ b ∈ D, response g q u b
  let P (y : I) := ∑ a ∈ U, ∑ b ∈ V, pairResponse g q a b y
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => response_nonneg g _ _ _
  have hP y : 0 ≤ P y := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => pairResponse_nonneg g hq _ _ _
  have hlocal (y) (hy : y ∈ Y) : d * H * P y ≤
      R * (R * (A * G)) * ∑ b ∈ D, pairResponse g q u b y := by
    calc
      _ ≤ R * response g q u y * P y :=
        mul_le_mul_of_nonneg_right (hmin y hy) (hP y)
      _ = R * (P y * response g q u y) := by ring
      _ ≤ R * ((D.card : ℝ) * (A * G) * ∑ b ∈ D, pairResponse g q u b y) :=
        mul_le_mul_of_nonneg_left (probe_sum_le hq hU hV hd (mul_pos hA hG).le
          (hrow y hy)) hR.le
      _ ≤ _ := by
        rw [mul_assoc R (R * (A * G))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard (mul_pos hA hG).le)
          (Finset.sum_nonneg fun b _ => pairResponse_nonneg g hq u b y)) hR.le
  have hs : d * H * (k * R ^ 2 * G * m) ≤ R * (R * (A * G)) * (2 * markMass g q u D Y) := by
    refine (mul_le_mul_of_nonneg_left hprobe (mul_nonneg hd' hH)).trans ?_
    rw [twice_markMass]
    simpa only [← Finset.mul_sum] using Finset.sum_le_sum hlocal
  change d * k / (2 * A) * m * H ≤ _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < R ^ 2 * G by positivity)
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial
end
