module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Drop.Axis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transfer difference of two transverse translates controls the
off-axis error by the inner to outer radius ratio. This factor is
essential when the inner radius stays bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop

open MeasureTheory Critical.Drop

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {δ a K : ℝ} {R s r : ℕ} {x : Site}

private theorem deviation (hν : Regular ν) (hR : 0 < R) (hδ : δ ≤ 1/32)
    (hx : x 0 = 0) (hw : ‖x‖ ≤ δ * R) :
    axial ν (8*(R/32)) - planeValue ν (8*(R/32)) x ≤
      2 * (32 * δ) * axial ν (R/32) := by
  let H := max (x 1).natAbs (x 2).natAbs
  have hi (i : Fin 3) : ((x i).natAbs : ℝ) ≤ δ * R := by
    simpa only [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using
      (norm_le_pi_norm x i).trans hw
  have hh : (H : ℝ) ≤ δ * R := by
    unfold H
    rw [Nat.cast_max]
    exact max_le (hi 1) (hi 2)
  have hR' : 0 < (R : ℝ) := by positivity
  have hm : (R : ℝ) < 32 * (↑(R/32 : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show R < 32 * (R/32 + 1) by omega)
  have hH : H ≤ R/32 := by
    have he : (H : ℝ) < ↑(R/32 : ℕ) + (1 : ℝ) := by
      linarith only [hh, hm, mul_le_mul_of_nonneg_right hδ hR'.le]
    have : H < R/32 + 1 := by exact_mod_cast he
    omega
  refine (plane_deviation hν le_rfl hH hx (le_max_left _ _) (le_max_right _ _)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (hν.axial_nonneg _)
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [← div_pow]
  have hratio : (H : ℝ) / (↑(R/32 : ℕ) + 1 : ℝ) ≤ 32 * δ := by
    have hd := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) H).trans hh) hR'
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh, mul_le_mul_of_nonneg_left hm.le hd]
  exact (pow_le_of_le_one (by positivity) (by linarith only [hratio, hδ]) (by decide : 2 ≠ 0)).trans
    hratio

private theorem error (hν : Regular ν) (hR : 0 < R) (hδ : δ ≤ 1/32) (hd : 0 < δ)
    (hx : x 0 = 0) (hw : ‖x‖ ≤ δ * R) (hs : R ≤ 2*s) (r : ℕ) :
    axial ν s - axial ν (s+r) - planeDiff ν s r x ≤
      128 * δ * ((r : ℝ) / R) * axial ν (R/32) := by
  let t := s - 8*(R/32)
  have he : 8*(R/32)+t = s := by unfold t; omega
  have hv := plane_variation hν hx (8*(R/32)) t r
  rw [he] at hv
  have hrt : (r : ℝ) / (2*t+1) ≤ 2 * ((r : ℝ) / R) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : (R : ℝ) ≤ 2 * (2*t + 1 : ℝ) := by
      exact_mod_cast (show R ≤ 2 * (2*t+1) by unfold t; omega)
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) r)]
  have h := deviation hν hR hδ hx hw
  refine (hv.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
  have ha := hν.axial_nonneg (R/32)
  exact (mul_le_mul_of_nonneg_right hrt (by positivity)).trans_eq (by ring)

/-- A lower bound at twice the outer radius and an upper bound at
one thirty-second of it suffice for a uniform gain in a narrow cone. -/
theorem narrow (ha : 0 < a) (hK : 0 < K) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧
      ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}, Regular ν →
      ∀ {R s r : ℕ} {x : Site} {D : ℝ}, 0 < R → R ≤ 2*s → s+r ≤ 2*R →
        x 0 = 0 → ‖x‖ ≤ δ * R → 0 ≤ D → a * D ≤ axial ν (2*R) →
        axial ν (R/32) ≤ K * D →
        b * ((r : ℝ) / R) * D ≤ planeDiff ν s r x := by
  obtain ⟨c, hc, hg⟩ := axial_gain
  let δ := min (1/32) (c*a/(256*K))
  have hd : 0 < δ := by unfold δ; positivity
  have he : 128 * δ * K ≤ c * a / 2 := by
    have hh : δ ≤ c*a/(256*K) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp hh]
  refine ⟨δ, c*a/2, hd, by positivity, ?_⟩
  intro N ν hν R s r x D hR hs hr hx hw hD hl hu
  have h₁ := (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ c * ((r : ℝ) / R))).trans (hg hν hR hr)
  have h₂ := (error hν hR (min_le_left _ _) hd hx hw hs r).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  have h₃ := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ ((r : ℝ) / R) * D)
  linarith only [h₁, h₂, h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Drop
