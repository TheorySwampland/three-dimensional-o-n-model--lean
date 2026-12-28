module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Transfer

/-!
# From one axial mirror to an arbitrary distant shell
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter

variable {P : Parity} {A M q : ℝ}

def WallPower (q A : ℝ) (r : ℕ) (P : Parity) : Prop :=
  ∀ X : Observable, Test r X P → ∀ M : ℝ, 0 < M → (∀ σ, |X σ| ≤ M) →
    ∀ L : ℕ, 2*r ≤ L → prediction X L ≤ bound A q r L M

theorem size_of_bound (hX : Test r X P) (h : ∀ σ, |X σ| ≤ M) :
    moment r X ≤ M ^ 6 := by
  have hp (σ) : |X σ| ^ 6 ≤ M^6 := pow_le_pow_left₀ (abs_nonneg _) (h σ) _
  simpa only [moment, sixth, integral_const, probReal_univ, one_smul] using
    integral_mono ((bounded_pow hX.bounded 6).integrable (freeCube (2*r))) (integrable_const _) hp

theorem prediction_of_bound (hr : 0 < r) (hX : Test r X P) (h : ∀ σ, |X σ| ≤ M) :
    prediction X r ≤ M := by
  refine (prediction_le_integral hr hX.bounded.1 (hX.bounded.integrable _)).trans ?_
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (hX.bounded.integrable (freeCube r)).abs (integrable_const _) h

theorem wall_power (ht : Current.BoundedTwist) (hs : Shell.Detects ν)
    (hA : 0 < A) (hq : 0 ≤ q)
    (hc : ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, r ≤ s → Control ν A q r s P) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r in atTop, WallPower q B r P := by
  obtain ⟨F,hF,hf⟩ := hs.transfers (predictionComparison ht) hq
  refine ⟨F*(1+A), by positivity, ?_⟩
  filter_upwards [hf,hc,eventually_gt_atTop 0] with r htr hctrl hr X hX M hM h L hL
  have hu (s : ℕ) (h₁ : 2*r ≤ s) (_ : s ≤ L) :
      (s:ℝ)^q * mirror ν X s ≤ A * (r:ℝ)^q * M := by
    have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
    have hxs := hctrl s (by omega) X M hX hM (size_of_bound hX h)
    refine (mul_le_mul_of_nonneg_left hxs (by positivity)).trans_eq ?_
    rw [bound, Real.div_rpow (Nat.cast_nonneg _) hs'.le]
    have := Real.rpow_pos_of_pos hs' q
    field_simp
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := htr L hL X hX.bounded hX.support _ (by positivity) hu
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hL' q)
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (prediction_of_bound hr hX h) (by positivity))
      le_rfl) hF.le).trans_eq ?_)
  rw [bound, Real.div_rpow (Nat.cast_nonneg _) hL'.le]
  have := Real.rpow_pos_of_pos hL' q
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
