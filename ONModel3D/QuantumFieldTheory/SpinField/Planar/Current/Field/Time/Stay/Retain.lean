module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Clock

/-! Combine the magnetic damage budget and the field clock
budget using a single cutoff on the terminal prefix. The two
errors are compared in the original, unnormalized row units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open Twist.Row.Jump (mean threshold observed)
open Scaling.Thermal.Length.Weak (level level_pos ghost reach)
open Scaling.Thermal.Length.Weak.Lower (cutoff cutoff_pos allowance_pos)
open Scaling.Thermal.Length.Weak.Loss (kept damage_continuous)
open scoped ENNReal

private theorem discard {x y z : ℝ≥0∞} {t C : ℝ} (ht : 0 < t)
    (h : ENNReal.ofReal t * x ≤ ENNReal.ofReal t * y + z)
    (hz : z ≤ ENNReal.ofReal (t*C)) :
    x ≤ y + ENNReal.ofReal C := by
  rw [ENNReal.ofReal_mul ht.le] at hz
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
  rw [mul_comm x,mul_comm (y + _),mul_add]
  exact h.trans (add_le_add le_rfl hz)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (S : Finset I) {h : ℝ} (hh : 0 ≤ h) {Q : Option I → ℝ} (P : Site → I) (a : I)
    {s t : ℕ} {c f : ℝ} {T : Option I → Prop}

open Scaling.Thermal.Length.Weak.Loss (incurred incurred_finite)

theorem damage (hq : 0 ≤ Q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hc : 0 < c) (hb : ¬ T none)
    (hcap : ∀ i ∈ box (3*s), Bridge.response (ghost G S hh) Q (some (P i)) none ≤ f) :
    let W := ghost G S hh
    let Y := mean G (Q ∘ some) P (box (3*s)) a
    let α := Scaling.Thermal.Length.Weak.Lower.allowance c
    reach W Q (some a) none T ≤
      kept W Q (some a) none T (observed G S hh P Q s) (threshold betaChi c s t) +
        ENNReal.ofReal (α⁻¹ * ((s:ℝ)/t)^6 * f * Y / Weak.density s) := by
  intro W Y α
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨Threshold.betaChi_pos,le_rfl⟩
  have hD : 0 < ((box (3*s)).card:ℝ) := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    positivity
  have hcut : 0 < threshold betaChi c s t :=
    mul_pos (cutoff_pos hc hβ hs ht) (pow_pos hD _)
  refine discard hcut (Scaling.Thermal.Length.Weak.Loss.markov W (box (3*s))
    (some ∘ P) hq (some a) hb _) ?_
  have h := (div_le_iff₀ (pow_pos hD 2)).mp
    (Scaling.Thermal.Length.Weak.Loss.window G S hh (box (3*s)) P hq a hD hcap)
  have hr := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (incurred_finite W _ _ hq _ _)] at hr
  refine hr.trans_eq (congrArg ENNReal.ofReal ?_)
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hα : 0 < α := allowance_pos hc
  have hd := Weak.density_pos hs
  change f * Y * _ = (α * ((t:ℝ)/s)^6 * Weak.density s * _) * _
  field_simp

private theorem combine {K α D C Y V : ℝ} {B : ℕ} (hk : 1 ≤ K)
    (hα : 0 ≤ α) (hd : 0 ≤ D) (hf : 0 ≤ f) (hy : 0 ≤ Y) (hv : 0 < V)
    (hc : α + D ≤ C) :
    ENNReal.ofReal (D * K^(B+2) * f * Y / V) + ENNReal.ofReal (α * K^6 * f * Y / V) ≤
      ENNReal.ofReal (C * K^(B+8) * f * Y / V) := by
  have hk' := zero_le_one.trans hk
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_comm,← add_div,← add_mul,← add_mul]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hf) hy) hv.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by omega)) hα)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by omega)) hd)

theorem retain (hq : 0 ≤ Q) (ht : 1 ≤ t) (hs : t ≤ s) (hc : 0 < c) (hb : ¬ T none)
    (hf : 0 ≤ f)
    (hcap : ∀ i ∈ box (3*s), Bridge.response (ghost G S hh) Q (some (P i)) none ≤ f)
    {B : ℕ} {D C : ℝ} (hd : 0 ≤ D)
    (hC : (Scaling.Thermal.Length.Weak.Lower.allowance c)⁻¹ + D ≤ C)
    {A : Finset Site}
    (hw : Weak.window (ghost G S hh) Q (some a) none (some ∘ P) (Weak.region s t \ A) ≤
      ENNReal.ofReal (D * ((s:ℝ)/t)^(B+2) * f * mean G (Q ∘ some) P (box (3*s)) a /
        Weak.density s * Volume.unit t)) :
    let W := ghost G S hh
    let Y := mean G (Q ∘ some) P (box (3*s)) a
    let D' := gate (observed G S hh P Q s) (threshold betaChi c s t) Q (some ∘ P) s t A
    reach W Q (some a) none T ≤ kept W Q (some a) none T D' 0 +
      ENNReal.ofReal (C * ((s:ℝ)/t)^(B+8) * f * Y / Weak.density s) := by
  intro W Y D'
  have hy : 0 ≤ Y := div_nonneg (Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..)
    (Nat.cast_nonneg _)
  have hm := markov W hq (some a) none T (damage_continuous W Q (box (3*s))
    (some ∘ P)).measurable (threshold betaChi c s t) (some ∘ P) s t A
  rw [mul_comm _ (Volume.unit t)] at hw
  have hz := discard (Volume.unit_pos ht) hm hw
  refine (damage G S hh P a hq (ht.trans hs) ht hc hb hcap).trans
    ((add_le_add hz le_rfl).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (combine ((one_le_div (Nat.cast_pos.mpr ht)).mpr (Nat.cast_le.mpr hs))
    (inv_nonneg.mpr (allowance_pos hc).le) hd hf hy (Weak.density_pos (ht.trans hs)) hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
