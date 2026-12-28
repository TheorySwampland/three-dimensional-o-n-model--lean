module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Regular

/-! Remove close probe pairs simultaneously from the transport and
the denominator. This keeps the common insertion coefficient exactly
canceled, without ever requiring an upper bound for it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing error)
open Observation.Lattice (value value_eq)
open scoped Topology

def retained (m : ℕ) (x : Fin 2 → Site) : ℝ := 1 - cut m (x 1 - x 0)

def away (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (p : RealTest) (m : ℕ)
    (H : (Fin 2 → Site) → ℝ) : ℝ :=
  ∑' x, retained m x * (weight ν a (fun _ => p) x * H x)

def restricted (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (p : RealTest) (m : ℕ) (i : Separate.Test) : ℝ :=
  let M := value ν a i.l i.f
  let N := away ν a p m (spinMoment ν (fun _ => 0))
  transported ν a i.l i.f - i.n * M / (2 * N) * away ν a p m (velocity ν (fun _ => 0))

theorem retained_nonneg (m : ℕ) (x : Fin 2 → Site) : 0 ≤ retained m x :=
  sub_nonneg.mpr (cut_le _ _)

theorem retained_le (m : ℕ) (x : Fin 2 → Site) : retained m x ≤ 1 :=
  sub_le_self _ (cut_nonneg _ _)

theorem separated {m : ℕ} (hm : 0 < m) {x : Fin 2 → Site} (hx : retained m x ≠ 0) :
    (m : ℝ) < dist (x 1) (x 0) := by
  rw [dist_eq_norm]
  by_contra! h
  exact hx (by rw [retained, cut_one hm (mem_box_norm.mpr h), sub_self])

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem away_eq (a : Spacing) (p : RealTest) (m : ℕ) (H : (Fin 2 → Site) → ℝ)
    (h : Summable (fun x => weight ν a (fun _ => p) x * H x)) :
    away ν a p m H = (∑' x, weight ν a (fun _ => p) x * H x) - portion ν a p m H := by
  rw [away, portion, ← h.tsum_sub (summable_cut h m)]
  exact tsum_congr fun x => by rw [retained, sub_mul, one_mul]

private theorem subtraction {M N F Y X Z E L B D : ℝ}
    (hL : 0 < L) (hN : L ≤ N) (hB : |M / (2 * N)| ≤ B) (hD : |Y| ≤ D)
    (hE : E ≤ L / 2) (hX : |X| ≤ E) (hZ : |Z| ≤ E) :
    L / 2 ≤ N - X ∧ |M / (2 * (N - X))| ≤ 2 * B ∧
    |(F - M / (2 * N) * Y) - (F - M / (2 * (N - X)) * (Y - Z))| ≤
      (B * (2 / L) * D + 2 * B) * E := by
  have h₀ := hL.trans_le hN
  have hl : L / 2 ≤ N - X := by linarith only [hN, hE, (le_abs_self _).trans hX]
  have hp := (half_pos hL).trans_le hl
  have hu : |M / (2 * (N - X))| ≤ 2 * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB zero_le_two)
    rw [abs_div, abs_div, abs_of_pos (mul_pos two_pos hp), abs_of_pos (mul_pos two_pos h₀),
      ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hx : N ≤ 2 * (N - X) := by linarith only [hN, hE, (le_abs_self _).trans hX]
    linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg M)]
  refine ⟨hl, hu, ?_⟩
  rw [show (F - M / (2 * N) * Y) - (F - M / (2 * (N - X)) * (Y - Z)) =
      M / (2 * N) * (N - X)⁻¹ * Y * X - M / (2 * (N - X)) * Z by field_simp; ring,
    add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have hi : |(N - X)⁻¹| ≤ 2 / L := by
      rw [abs_of_pos (inv_pos.mpr hp), inv_le_iff_one_le_mul₀ hp, div_mul_eq_mul_div,
        one_le_div hL]
      linarith only [hl]
    rw [abs_mul, abs_mul, abs_mul]
    have hb := (abs_nonneg _).trans hB
    have hd := (abs_nonneg _).trans hD
    exact mul_le_mul (mul_le_mul (mul_le_mul hB hi (abs_nonneg _) hb) hD
      (abs_nonneg _) (by positivity)) hX (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul hu hZ (abs_nonneg _) ((abs_nonneg _).trans hu)

variable {ξ τ δ B : ℝ}

theorem comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t))) :
    ∃ L K C : ℝ, 0 < L ∧ 0 ≤ K ∧ 0 ≤ C ∧ ∀ᶠ t in atTop,
      let a := spacing t
      let m := width ξ τ t
      let N := away ν a p m (spinMoment ν (fun _ => 0))
      L ≤ N ∧ |i.n * value ν a i.l i.f / (2 * N)| ≤ K ∧
      |residual ν a p i - restricted ν a p m i| ≤ C * error ξ t ^ (τ * δ) := by
  obtain ⟨L, hL, hl⟩ := lower_reference hν hS hp
  obtain ⟨K, hK, hk⟩ := bounded_coefficient hν hS hp i
  obtain ⟨D, hD, hd⟩ := bounded_transport hν hS (fun _ => 0) (fun _ : Fin 2 => p)
  obtain ⟨C, hC, hc⟩ := power hν p hξ hξ₁ hτ hδ hB hr
  have he := (tendsto_power hξ (mul_pos hτ hδ)).const_mul C
  rw [mul_zero] at he
  refine ⟨L / 2, 2 * K, (K * (2 / L) * D + 2 * K) * C, by positivity, by positivity,
    by positivity, ?_⟩
  filter_upwards [hl, hk, hd, hc, he.eventually_le_const (half_pos hL)] with t hl' hk' hd' hc' he'
  have hcoef : |i.n * value ν (spacing t) i.l i.f /
      (2 * value ν (spacing t) (fun _ => 0) (fun _ : Fin 2 => p))| ≤ K := by
    rw [value_eq _ _ hν hS, value_eq _ _ hν hS]
    exact hk'
  dsimp only
  rw [residual, restricted, away_eq (spacing t) p (width ξ τ t)
    (spinMoment ν (fun _ => 0)) (summable_term (fun _ => 0) (fun _ => p) ν _),
    away_eq (spacing t) p (width ξ τ t) (velocity ν (fun _ => 0))
      (hasSum_velocity (fun _ => 0) (fun _ => p) _ hν).summable, mul_assoc _ C]
  exact subtraction hL hl' hcoef hd' he' hc'.1 hc'.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
end
