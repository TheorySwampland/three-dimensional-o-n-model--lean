module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Region

/-! Intervals may start at an exact record or a fixed number of
steps after one. In either case there is enough ordinary history
at the left endpoint to start the interval estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked.Series (indices base record_regular)
open NonGaussian.Charge (Regular)
open Region.Interval (Peak value value_ge)
open IntegerCharge.Growth.History (count)

local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

def error (α : ℝ) (b : ℕ) := (2:ℝ)^((1+α)*b+(1+α))

variable {α : ℝ} {l b i n : ℕ}

theorem error_ge (hα : 0 < α) (b : ℕ) : 1 ≤ error α b :=
  Real.one_le_rpow one_le_two (by positivity)

theorem shifted_history (hα : 0 < α) (hi : i ∈ shifted (indices χ (1+α)) b) :
    Regular (X betaChi) (1+α) (error α b) (2^i) := by
  rcases hi with hi|⟨j,hj,rfl⟩
  · have h := base (β := Label.critical) (by positivity : 0 ≤ 1+α) hi
    intro t ht hti
    have hp := Scaling.Thermal.Length.positive (β := betaChi)
      ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩ (2^i)
    exact (h t ht hti).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two
        (le_add_of_nonneg_left (by positivity))) (by positivity)) hp.le)
  exact record_regular (β := Label.critical) (by positivity) hj b

def Retention (l : ℕ) (η : ℝ) (b : ℕ) : Prop :=
  ∀ δ ∈ Set.Ioc (0:ℝ) η, ∃ a α τ A : ℝ, 0 < a ∧ a ≤ 1/2 ∧ 0 < α ∧ α < δ ∧ 0 ≤ τ ∧ τ < α ∧
    ∀ ζ > (0:ℝ), ∃ᶠ k : ℕ in atTop, ∃ k₀ J I g : ℕ, ∃ D : ℝ, 1 ≤ g ∧ 0 ≤ D ∧
      ∀ᶠ r : ℕ in atTop, ∀ i n : ℕ, n-i = r →
      Regular (X betaChi) (1+η) (error η b) (2^i) → Peak l i n δ →
        let N := ⌊a*(r:ℝ)⌋₊
        ∃ P : ℕ → Prop, (count {v | IsRecord χ (1+α) v ∧ ¬P v} (n-N) n:ℝ) ≤ ζ*N ∧
          ∀ m : ℕ, n-N ≤ m → g ≤ m → m+g ≤ n → IsRecord χ (1+α) m →
          ∀ L : List Budget.Segment, Admissible χ α k₀ k J (n-g) L →
            (∀ t ∈ L, t.long = true ∧ m+g ≤ t.u ∧ P t.v) →
            ∃ U : ℝ, U ≤ (2:ℝ)^(A * L.length) ∧
              value l n / value l m ≤
                D * U * ((↑(2^m:ℕ):ℝ) / ↑(2^n:ℕ)) * (X betaChi (2^n) / X betaChi (2^m)) *
                  ((L.drop I).map (Long.cost ν τ k)).prod


theorem drift_of_power (hl : 4 ≤ l) (hα : 0 < α) (b : ℕ)
    (h : ∀ δ ∈ Set.Ioc (0:ℝ) α, ∃ K ≥ (1:ℝ), ∀ i n : ℕ, i ≤ n →
      Regular (X betaChi) (1+α) (error α b) (2^i) →
        value l n ≤ K * ((2:ℝ)^(n-i))^δ * value l i) :
    Drift (logPrice l) (shifted (indices χ (1+α)) b) := by
  intro θ hθ
  let δ := min θ α
  have hδ : δ ∈ Set.Ioc (0:ℝ) α := ⟨lt_min hθ hα,min_le_right ..⟩
  obtain ⟨K,hK,hbound⟩ := h δ hδ
  have hl' : 1 ≤ l := by omega
  refine ⟨Real.logb 2 K,fun i hi n hn => ?_⟩
  have hv := zero_lt_one.trans_le (value_ge hl' i)
  have hx := hbound i n hn (shifted_history hα hi)
  have hh := Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le (value_ge hl' n)) hx
  rw [Real.logb_mul (by positivity) hv.ne',Real.logb_mul (by positivity) (by positivity),
    ← Real.rpow_natCast_mul two_pos.le,Real.logb_rpow two_pos (by norm_num),
    Nat.cast_sub hn] at hh
  unfold logPrice
  have hδ' : δ ≤ θ := min_le_left ..
  linarith only [hh,mul_le_mul_of_nonneg_right hδ'
    (sub_nonneg.mpr (Nat.cast_le.mpr hn : (i:ℝ) ≤ n))]

theorem Retention.drift (h : Retention l α b) (hl : 4 ≤ l) (hα : 0 < α) :
    Drift (logPrice l) (shifted (indices χ (1+α)) b) := by
  refine drift_of_power hl hα b fun δ hδ => ?_
  obtain ⟨a,σ,τ,A,ha,ha',hσ,hσ',hτ,hτ',hp⟩ := h δ hδ
  exact Region.Interval.estimate hl (error_ge hα b) hδ.2 ha ha' hσ hσ' hτ hτ' A hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
end
