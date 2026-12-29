module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Center.Exhaust
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate the contraction at fixed dyadic increments below the
endpoint scale. Each finite chain can use a common exhaustion cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (twoPoint_pos)
open Real
open scoped ENNReal

/-- Power obtained from one contraction per `J` dyadic scales. -/
def diameterExponent (q : ℝ) (J : ℕ) : ℝ := -log q / log ((2 : ℝ)^J)

theorem diameterExponent_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {J : ℕ} (hJ : 0 < J) :
    0 < diameterExponent q J := by
  have hB : (1 : ℝ) < (2 : ℝ)^J := by
    simpa only [pow_zero] using (pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num) hJ)
  exact div_pos (neg_pos.mpr (log_neg hq₀ hq₁)) (log_pos hB)

private theorem iterate_le {q e G : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (he : 0 ≤ e)
    (n : ℕ) (f : ℕ → ℝ) (hG : f n ≤ G) (hf : ∀ i < n, f i ≤ q * f (i + 1) + e) :
    f 0 ≤ q^n * G + (n : ℝ) * e := by
  induction n generalizing f with
  | zero => simpa using hG
  | succ n ih =>
    have hi := ih (fun i => f (i + 1)) hG (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
    have hs := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg n) he) hq'
    calc
      f 0 ≤ q * f 1 + e := hf 0 (Nat.zero_lt_succ n)
      _ ≤ q * (q^n * G + (n : ℝ) * e) + e := add_le_add (mul_le_mul_of_nonneg_left hi hq) le_rfl
      _ ≤ _ := by rw [pow_succ', Nat.cast_succ]; linarith only [hs]

variable {x y : Site} {z : ℤ} {r s j₀ J : ℕ} {q ε : ℝ}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem dyadic_decay (hν : IsFreeBoundaryState betaChi ν) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hJ : 0 < J) (hr : 1 ≤ r) (hs : 1 ≤ s) (hε : 0 < ε)
    (hstep : ∀ j ≥ j₀, 2^(j + J) ≤ s → ∀ e > (0 : ℝ),
      ∀ᶠ m in atTop, ∀ a b : ↥(box m), a.val = x → b.val = y →
        (mass z (2^j) a b).toReal ≤ q * (mass z (2^(j + J)) a b).toReal + e) :
    ∀ᶠ m in atTop, ∀ a b : ↥(box m), a.val = x → b.val = y →
      (mass z r a b).toReal ≤
        ((2 : ℝ)^(j₀ + 1 + J)) ^ diameterExponent q J *
          ((r : ℝ) / s) ^ diameterExponent q J * twoPoint ν (y - x) + ε := by
  let j := j₀ + (Nat.log 2 r + 1)
  let u : ℕ := 2^j
  let B : ℕ := 2^J
  let n := Nat.log B (s / u)
  have hj : j₀ ≤ j := Nat.le_add_right _ _
  have hu : 0 < u := by unfold u; positivity
  have hB : 1 < B := by
    simpa only [B, pow_zero] using (pow_lt_pow_right₀ (show (1 : ℕ) < 2 by decide) hJ)
  have hru : r ≤ u := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) r).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have huz : u ≤ 2^(j₀ + 1) * r := by
    calc
      u = 2^(j₀ + 1) * 2^(Nat.log 2 r) := by simp only [u, j, pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have hsize : s ≤ 2^(j₀ + 1 + J) * r * B^n := by
    have hn := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_pow_succ_log_self hB (s / u))
    change s < B^(n + 1) * u at hn
    refine hn.le.trans ?_
    calc
      _ = B^n * (u * B) := by rw [pow_succ]; ac_rfl
      _ ≤ B^n * ((2^(j₀ + 1) * r) * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ huz)
      _ = _ := by simp only [B, pow_add]; ac_rfl
  have hscale (i : ℕ) (hi : i < n) : 2^(j + i * J + J) ≤ s := by
    have hnz : s / u ≠ 0 := by
      intro hz
      have hzero : n = 0 := by simp [n, hz]
      omega
    have hv : B^(i + 1) ≤ s / u := (Nat.pow_le_pow_right (zero_lt_one.trans hB)
      (Nat.succ_le_iff.mpr hi)).trans (Nat.pow_log_le_self B hnz)
    calc
      _ = B^(i + 1) * u := by
        rw [show j + i * J + J = j + (i + 1) * J by simp [Nat.add_mul, Nat.add_assoc],
          pow_add, mul_comm, Nat.mul_comm (i + 1) J, pow_mul]
      _ ≤ s := (Nat.le_div_iff_mul_le hu).mp hv
  let κ := diameterExponent q J
  let C : ℝ := 2^(j₀ + 1 + J)
  have hκ : 0 < κ := diameterExponent_pos hq₀ hq₁ hJ
  have hC : 0 ≤ C := by unfold C; positivity
  have hB' : (1 : ℝ) < (B : ℝ) := Nat.one_lt_cast.mpr hB
  have hB₀ := zero_lt_one.trans hB'
  have hBcast : (B : ℝ) = (2 : ℝ)^J := by simp [B]
  have hpower : ((B : ℝ)⁻¹)^κ = q := by
    rw [rpow_def_of_pos (inv_pos.mpr hB₀), log_inv]
    have hlog := (log_pos hB').ne'
    have hh : -log (B : ℝ) * κ = log q := by
      change -log (B : ℝ) * (-log q / log ((2 : ℝ)^J)) = log q
      rw [← hBcast]
      field_simp [hlog]
    rw [hh, exp_log hq₀]
  have hqpow : q^n ≤ C^κ * ((r : ℝ) / s)^κ := by
    have hsz : (s : ℝ) ≤ C * r * (B : ℝ)^n := by
      have h : (s : ℝ) ≤ (↑(2^(j₀ + 1 + J) * r * B^n : ℕ) : ℝ) := Nat.cast_le.mpr hsize
      simpa only [C, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have hh : (((B : ℝ)^n)⁻¹) ≤ C * ((r : ℝ) / s) := by
      rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ (pow_pos hB₀ _) (by positivity), one_mul]
      exact hsz
    calc
      q^n = (((B : ℝ)^n)⁻¹)^κ := by
        rw [← inv_pow, ← rpow_natCast_mul (inv_nonneg.mpr hB₀.le), mul_comm (n : ℝ),
          rpow_mul_natCast (inv_nonneg.mpr hB₀.le), hpower]
      _ ≤ (C * ((r : ℝ) / s))^κ := rpow_le_rpow (by positivity) hh hκ.le
      _ = _ := mul_rpow hC (by positivity)
  let e := ε / ((n : ℝ) + 1)
  have he : 0 < e := by dsimp only [e]; positivity
  have herror : (n : ℝ) * e ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq ?_
    dsimp only [e]
    field_simp
  have hlate := (eventually_all_finset (range n)).mpr fun i hi =>
    hstep (j + i * J) (hj.trans (Nat.le_add_right _ _)) (hscale i (mem_range.mp hi)) e he
  filter_upwards [hlate] with m hm a b hax hby
  let f (i : ℕ) := (mass z (2^(j + i * J)) a b).toReal
  have hG : f n ≤ twoPoint ν (y - x) := by
    refine ENNReal.toReal_le_of_le_ofReal (twoPoint_pos hν _).le ?_
    rw [← hax, ← hby]
    exact mass_le hν _ _ a b
  have hiter : f 0 ≤ q^n * twoPoint ν (y - x) + (n : ℝ) * e :=
    iterate_le hq₀.le hq₁.le he.le n f hG fun i hi => by
      simpa only [f, Nat.add_mul, one_mul, Nat.add_assoc] using hm i (mem_range.mpr hi) a b hax hby
  have hmru : mass z r a b ≤ mass z u a b := by
    rw [mass_tight, mass_tight]
    exact sample_mono a b (tight_mono hru)
  have hfinite : mass z u a b ≠ ⊤ := by rw [mass_tight]; exact sample_ne_top _ _ _
  have hmono : (mass z r a b).toReal ≤ f 0 := by
    simpa only [f, u, zero_mul, add_zero] using ENNReal.toReal_mono hfinite hmru
  exact hmono.trans (hiter.trans (add_le_add
    (mul_le_mul_of_nonneg_right hqpow (twoPoint_pos hν _).le) herror))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
