module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Sink.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Ordinary history implies a charge-two history throughout the closed
temperature band. The exponent gap is ρ - (3-α) when the ordinary
susceptibility has exponent 1+α. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

open NonGaussian.Long.Range
open Qualification (amplitude)
open NearLeg (width)

variable {α B ρ U : ℝ} {i j : ℕ}

/-- At a qualifying radius the ordinary axial value is comparable
to the box density, including the finitely many initial radii. -/
theorem density (hα : 0 < α) (hB : 0 < B) :
    ∃ c > (0:ℝ), ∀ (β : Band) (j : ℕ), Charge.Regular (X β) (1+α) B (2^j) →
      c * A (XY.freeState β) (2^j) ≤ g β j ∧
      g β j ≤ Critical.pointDecayConstant * A (XY.freeState β) (2^j) := by
  obtain ⟨c, hc, he⟩ := axial hα hB
  obtain ⟨N, hn⟩ := eventually_atTop.mp he
  let a := g (NonGaussian.betaChi/2) N
  let V := X NonGaussian.betaChi (2^N)
  have ht := half_pos NonGaussian.Threshold.betaChi_pos
  have ha : 0 < a := free_axial_pos ht _
  have ht' : NonGaussian.betaChi ∈ Set.Ioc 0 NonGaussian.betaChi :=
    ⟨NonGaussian.Threshold.betaChi_pos, le_rfl⟩
  have hV : 0 < V := positive ht' _
  have hd := lt_min hc (div_pos ha hV)
  refine ⟨min c (a/V), hd, ?_⟩
  intro β j h
  have hν := Active.band β
  refine ⟨?_, Record.Axis.regular_upper hν.regular (one_le_pow₀ one_le_two)⟩
  have hp := hν.A_pos (by positivity : 0 < (2:ℕ)^j)
  rcases le_total N j with hj | hj
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) hp.le).trans (hn j hj β h)
  · have hr : 2^j ≤ (2:ℕ)^N := Nat.pow_le_pow_right (by decide) hj
    have hβ := in_band β.property
    have hl : a ≤ g β j :=
      (StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono ht.le β.property.1 _).trans
        (hν.regular.axial_antitone hr)
    have hX : X β (2^j) ≤ V := by
      refine (mono hβ hr).trans ?_
      exact Finset.sum_le_sum fun x _ =>
        StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono hβ.1.le β.property.2 x
    have hu : A (XY.freeState β) (2^j) ≤ V := by
      have he' : (1:ℝ) ≤ (↑(2^j:ℕ):ℝ)^3 :=
        one_le_pow₀ (by exact_mod_cast (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^j))
      exact (div_le_self (hν.boxSum_pos (2^j)).le he').trans hX
    exact (mul_le_mul (min_le_right ..) hu hp.le (div_pos ha hV).le).trans
      ((div_mul_cancel₀ a hV.ne').le.trans hl)

private theorem gap {s t x y b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hy : 0 < y) (hb : 0 < b) (hU : 0 < U)
    (hx : x ≤ B * (s⁻¹)^(1+α) * y)
    (hv : s⁻¹ * (y / (s*t)^3) * b ≤ U * (x / t^3) * ((s⁻¹)^ρ * b)) :
    s^(ρ - (3-α)) ≤ B * U := by
  have h := hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hx (by positivity : 0 ≤ t^3)) hU.le) (by positivity))
  rw [Real.inv_rpow hs.le, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_one] at h
  rw [show ρ - (3-α) = ρ+α-3 by ring, Real.rpow_sub hs, Real.rpow_add hs, Real.rpow_ofNat]
  field_simp at h ⊢
  linarith only [h]

theorem radius_bound (β : Band) (hU : 0 < U) (hij : i ≤ j)
    (h : Charge.Regular (X β) (1+α) B (2^j))
    (he : width (XY.freeState β) ρ j =
      ((2:ℝ)^i / 2^j)^ρ * amplitude (XY.freeState β) (2^i))
    (hv : ((2:ℝ)^i / 2^j) * A (XY.freeState β) (2^j) * amplitude (XY.freeState β) (2^i) ≤
      U * A (XY.freeState β) (2^i) * width (XY.freeState β) ρ j) :
    ((2:ℝ)^(j-i))^(ρ - (3-α)) ≤ B * U := by
  have hν := Active.band β
  have ht := h (2^i) (one_le_pow₀ one_le_two) (Nat.pow_le_pow_right (by decide) hij)
  have hs : (2:ℝ)^i / 2^j = ((2:ℝ)^(j-i))⁻¹ := by
    rw [← inv_div ((2:ℝ)^j), inv_inj, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hij]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_two, hs] at ht
  rw [he, hs] at hv
  change ((2:ℝ)^(j-i))⁻¹ * (X β (2^j) / (↑(2^j:ℕ):ℝ)^3) *
      amplitude (XY.freeState β) (2^i) ≤
    U * (X β (2^i) / (↑(2^i:ℕ):ℝ)^3) *
      ((((2:ℝ)^(j-i))⁻¹)^ρ * amplitude (XY.freeState β) (2^i)) at hv
  have he' : (2:ℝ)^j = 2^(j-i) * 2^i := by rw [← pow_add, Nat.sub_add_cancel hij]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_two, he'] at hv
  exact gap (by positivity) (by positivity : 0 < (2:ℝ)^i)
    (positive (in_band β.property) (2^j)) (hν.amplitude_pos (2^i)) hU ht hv

/-- The maximizing radius stays within a bounded number of steps
of the terminal record. The two-shell test is needed only at
charge records. -/
theorem location (hα : 0 < α) (hα' : α < 1) (hρ : 3-α < ρ) (hr : ρ < 3) (hB : 0 < B) :
    ∃ N : ℕ, ∀ (β : Band) (j : ℕ), Charge.Regular (X β) (1+α) B (2^j) →
      ∃ i : ℕ, i ≤ j ∧ j ≤ i + N ∧
        Charge.Regular (amplitude (XY.freeState β)) (-ρ) ((2:ℝ)^ρ) (2^i) ∧
        width (XY.freeState β) ρ j ≤ amplitude (XY.freeState β) (2^i) := by
  have hp : 0 ≤ ρ := by linarith only [hα', hρ]
  obtain ⟨U, hU, M, hh⟩ := visit hα hα' hρ hr hB
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hρ)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_gt_atTop (B * U))
  refine ⟨max N M, ?_⟩
  intro β j h
  have hν := Active.band β
  obtain ⟨i, hi, hi', he⟩ := dyadicWeight_witness hν.amplitude_pos ρ j
  have hr' := regular_of_record hν.amplitude_pos hν.amplitude_antitone hp hi'
  refine ⟨i, hi, ?_, hr', ?_⟩
  · by_contra! hn
    exact (hN (j-i) (by omega)).not_ge (radius_bound β hU hi h he
      (hh β i j (by omega) h hr'))
  · refine he.le.trans (mul_le_of_le_one_left (hν.amplitude_pos _).le ?_)
    exact Real.rpow_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ one_le_two hi)) hp

/-- Uniform transfer at every dyadic radius on the entire band. -/
theorem uniform (hα : 0 < α) (hα' : α < 1) (hρ : 3-α < ρ) (hr : ρ < 3) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : Band) (j : ℕ), Charge.Regular (X β) (1+α) B (2^j) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^j) := by
  have hp : 0 ≤ ρ := by linarith only [hα', hρ]
  obtain ⟨N, hl⟩ := location hα hα' hρ hr hB
  obtain ⟨c, hc, hh⟩ := Sink.multiple hp (2^N)
  refine ⟨max 1 ((2:ℝ)^ρ * c⁻¹), le_max_left .., ?_⟩
  intro β j h
  obtain ⟨i, _, hj, hi, hw⟩ := hl β j h
  have hν := Active.band β
  have hs : 2^j ≤ 2^N * (2:ℕ)^i := by
    rw [← pow_add, Nat.add_comm N]
    exact Nat.pow_le_pow_right (by decide) hj
  have hu := (le_inv_mul_iff₀ hc).mpr ((hh β i hi).trans (hν.amplitude_antitone hs))
  apply (regular_iff_weight (by positivity)).mpr
  refine (weight_le_dyadicWeight hν.amplitude_pos hν.amplitude_antitone hp j).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hν.amplitude_pos _).le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.trans hu) (by positivity)

/-- The two comparisons at a terminal history of exponent p in (1,2).
The charge envelope ranges over every integer radius in the history. -/
theorem comparison {p : ℝ} (hp : 1 < p) (hp' : p < 2) (hρ : 4-p < ρ) (hr : ρ < 3)
    (hB : 0 < B) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (β : Band) (j : ℕ), Charge.Regular (X β) p B (2^j) →
      c * A (XY.freeState β) (2^j) ≤ g β j ∧
      g β j ≤ Critical.pointDecayConstant * A (XY.freeState β) (2^j) ∧
      Long.Range.weight (amplitude (XY.freeState β)) ρ (2^j) ≤ C * amplitude (XY.freeState β) (2^j) := by
  obtain ⟨c, hc, hh⟩ := density (sub_pos.mpr hp) hB
  obtain ⟨C, hC, hu⟩ := uniform (sub_pos.mpr hp) (by linarith only [hp'])
    (by linarith only [hρ] : 3-(p-1) < ρ) hr hB
  refine ⟨c, C, hc, hC, ?_⟩
  intro β j h
  rw [show p = 1+(p-1) by ring] at h
  exact ⟨(hh β j h).1, (hh β j h).2, (regular_iff_weight (by positivity)).mp (hu β j h)⟩

theorem regular (hα : 0 < α) (hα' : α < 1/8) (hρ : 3-α < ρ) (hr : ρ < 3) (hB : 0 < B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) B (2^j) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^j) := by
  obtain ⟨C, hC, hh⟩ := uniform hα (by linarith only [hα']) hρ hr hB
  exact ⟨C, hC, Eventually.of_forall fun j β => hh β j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer
end
