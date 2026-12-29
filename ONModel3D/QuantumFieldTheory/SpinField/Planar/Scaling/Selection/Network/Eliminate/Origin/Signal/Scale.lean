module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! The cell weights at a fixed physical width are uniformly bounded
in the axial magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Scale

open Critical Filter NonGaussian MeasureTheory
open NonGaussian.Threshold
open Stress.Fixed.Construction.Mesh
open Equator.Rigid (axialUnit)

variable {ν : Grid.Law} {m : ℕ}

def factor (hν : IsFreeBoundaryState betaChi ν) (d : Match.Design m)
    (b : Spacing) (s : ℕ) (u : Fin m → ℝ) (j : Fin m) : ℝ :=
  (Real.sqrt (u j) * Real.sqrt ((d.k : ℝ)^3) * Grid.normalization ν ((s : ℝ) / d.M)) /
    (b.val^3 * (axialUnit hν b).val)

private theorem susceptibility (hν : IsFreeBoundaryState betaChi ν)
    {b : Spacing} {ℓ c : ℝ} (hℓ : 2 ≤ ℓ) (he : b.val * ℓ = c) :
    ℓ^3 * axial ν (meshRadius b) ≤
      (pointDecayConstant * (max 1 (2*c))^3) * boxSum ν (2 * ⌊ℓ⌋₊) := by
  let R := meshRadius b
  let S := 2 * ⌊ℓ⌋₊
  let r := min R S
  let K : ℝ := max 1 (2*c)
  have hS : ℓ ≤ (S : ℝ) := by
    push_cast [S]
    linarith [Nat.lt_floor_add_one ℓ]
  have hp : 0 < r := lt_min (meshRadius_pos b)
    (Nat.cast_pos.mp ((by linarith : 0 < ℓ).trans_le hS))
  have hR : ℓ ≤ (2*c) * (R : ℝ) := by
    have hb := (inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr (meshRadius_pos b))).mp
      (inv_meshRadius_le b)
    have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ c from he ▸
      mul_nonneg b.property.le (by linarith))
    apply (le_of_mul_le_mul_left ?_ b.property)
    simpa only [mul_one, ← he, mul_assoc, mul_left_comm, mul_comm] using hc
  have hkr : ℓ ≤ K * (r : ℝ) := by
    have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
    have hr : (r : ℝ) = min (R : ℝ) (S : ℝ) := Nat.cast_min _ _
    rw [hr, mul_min_of_nonneg _ _ hK]
    exact le_min
      (hR.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
      (hS.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)))
  have hax : axial ν R ≤ pointDecayConstant * boxSum ν S / (r : ℝ)^3 :=
    ((axial_antitone hν (min_le_left R S)).trans (axial_upper hν hp)).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (boxSum_mono hν (min_le_right R S))
          pointDecayConstant_pos.le) (by positivity))
  calc
    ℓ^3 * axial ν R ≤ (K * (r : ℝ))^3 * axial ν R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hkr 3)
        (axial_pos hν R).le
    _ = K^3 * ((r : ℝ)^3 * axial ν R) := by rw [mul_pow, mul_assoc]
    _ ≤ K^3 * (pointDecayConstant * boxSum ν S) :=
      mul_le_mul_of_nonneg_left
        (by simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < (r : ℝ)^3)).mp hax)
        (by positivity)
    _ = _ := by ring

private theorem ratio_le (hν : IsFreeBoundaryState betaChi ν)
    {b : Spacing} {ℓ c : ℝ} (hℓ : 2 ≤ ℓ) (he : b.val * ℓ = c) :
    Grid.normalization ν ℓ / (b.val^3 * (axialUnit hν b).val) ≤
      Real.sqrt (pointDecayConstant * (max 1 (2*c))^3) / c^3 := by
  let A := axial ν (meshRadius b)
  let Q := boxSum ν (2 * ⌊ℓ⌋₊)
  let C := pointDecayConstant * (max 1 (2*c))^3
  have hl : 0 < ℓ := by linarith
  have hA : 0 < A := axial_pos hν _
  have hQ : 0 < Q := boxSum_pos hν _
  have hC : 0 < C := mul_pos pointDecayConstant_pos
    (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  have hbox : ℓ^3 * A ≤ C * Q := susceptibility hν hℓ he
  have hvar : A / 2 / (ℓ^3 * Q) ≤ C / ℓ^6 := by
    apply (le_div_iff₀ (pow_pos hl _)).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos (pow_pos hl _) hQ)).2
    calc
      A / 2 * ℓ^6 ≤ (ℓ^3 * A) * ℓ^3 := by
        rw [show (ℓ^3 * A) * ℓ^3 = A * ℓ^6 by ring]
        exact mul_le_mul_of_nonneg_right (half_le_self hA.le) (pow_nonneg hl.le _)
      _ ≤ (C * Q) * ℓ^3 := mul_le_mul_of_nonneg_right hbox (pow_nonneg hl.le _)
      _ = C * (ℓ^3 * Q) := by ring
  have hinv : Grid.normalization ν ℓ / (b.val^3 * (axialUnit hν b).val) =
      Real.sqrt (A / 2 / (ℓ^3 * Q)) / b.val^3 := by
    change (Real.sqrt (ℓ^3 * Q))⁻¹ / (b.val^3 * (Real.sqrt (A / 2))⁻¹) = _
    rw [Real.sqrt_div (half_pos hA).le]
    field_simp [b.property.ne', (Real.sqrt_pos.mpr (mul_pos (pow_pos hl _) hQ)).ne',
      (Real.sqrt_pos.mpr (half_pos hA)).ne']
  rw [hinv]
  refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hvar) (pow_nonneg b.property.le _)).trans_eq ?_
  rw [Real.sqrt_div hC.le, show ℓ^6 = (ℓ^3)^2 by ring, Real.sqrt_sq (pow_nonneg hl.le _),
    div_div, ← mul_pow, mul_comm ℓ b.val, he]

theorem bound (hν : IsFreeBoundaryState betaChi ν) (d : Match.Design m)
    {a : ℕ → Spacing} {s : ℕ → ℕ} {c : ℝ} {u : ℕ → Fin m → ℝ}
    (ha : Vanishing a) (hc : 0 < c)
    (he : ∀ᶠ i in atTop, (a i).val * ((s i : ℝ) / d.M) = c)
    (hu : ∀ i j, u i j ∈ Set.Icc (1 : ℝ) 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ j, |factor hν d (a i) (s i) (u i) j| ≤ B := by
  let K := Real.sqrt (pointDecayConstant * (max 1 (2*c))^3) / c^3
  have hK : 0 < K := by
    exact div_pos
      (Real.sqrt_pos.mpr (mul_pos pointDecayConstant_pos
        (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _))) (pow_pos hc _)
  have hk : 0 < Real.sqrt ((d.k : ℝ)^3) :=
    Real.sqrt_pos.mpr (pow_pos (by linarith [d.hk]) _)
  refine ⟨Real.sqrt 2 * Real.sqrt ((d.k : ℝ)^3) * K, by positivity, ?_⟩
  filter_upwards [Tendsto.eventually_le_const (half_pos hc) ha, he] with i hi hei j
  let ℓ := (s i : ℝ) / d.M
  have hℓ : 2 ≤ ℓ := by
    apply le_of_mul_le_mul_left _ (a i).property
    change (a i).val * 2 ≤ (a i).val * ((s i : ℝ) / d.M)
    rw [hei]
    linarith
  have hratio : Grid.normalization ν ℓ / ((a i).val^3 * (axialUnit hν (a i)).val) ≤ K :=
    ratio_le hν hℓ hei
  have hn : 0 ≤ Grid.normalization ν ℓ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hd : 0 ≤ (a i).val^3 * (axialUnit hν (a i)).val :=
    mul_nonneg (pow_nonneg (a i).property.le _) (axialUnit hν (a i)).property.le
  have hr := div_nonneg hn hd
  rw [factor, mul_div_assoc, abs_of_nonneg (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) hk.le) hr)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hu i j).2) hk.le)
    hratio hr (by positivity)
