module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Budget

/-! From the endpoint budget to the net cost per label, deficit-mirror.md, L7.3 and L7.4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough

open Finset

variable {B f n g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f} {D : Finset (Tag f n)}

open MeasureTheory
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {M : ℕ} {C η : ℝ}

theorem Scales.rate (hs : Scales g W R s) (hd : 0 < double i j ν R) (M : ℕ) (C η : ℝ) :
    Box.rate M W C (double i j ν R * (R / W:ℝ)^(1+η)) / unit i j ν R =
      (C*M)^7000 * (R/W:ℝ)^(-1+2*η) := by
  have hW : 0 < (W:ℝ) := by exact_mod_cast hs.w_one
  have hR : 0 < (R:ℝ) := by exact_mod_cast hs.w_one.trans hs.le
  have hx := zero_lt_one.trans_le hs.ratio
  rw [Box.rate, Mixed.unit, unit, show -1 + 2*η = (1+η)*((2:ℕ):ℝ)-((3:ℕ):ℝ) by push_cast; ring,
    Real.rpow_sub hx, Real.rpow_mul_natCast hx.le, Real.rpow_natCast]
  field_simp

theorem Scales.block (hs : Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (hI : Block.Input i j ν M W g C (double i j ν R * (R/W:ℝ)^(1+η)))
    (h₀ : 0 < double i j ν R) (r : Fin n → Fin B) (hd : 2 * #D ≤ M) :
    |A.block i j ν R K r D| ≤
      ((196 * cost b * (C*M)^7002) * (R/W:ℝ)^(1+2*η+3*s+6*ε))^#D * (R/W:ℝ)^#(D ∩ A.except n) := by
  have hx := zero_lt_one.trans_le hs.ratio
  have hc := cost_one (zero_le_one.trans h.shift.one_le)
  have hC := hI.bnd
  have hb := Box.basic h hI r hd
  rw [hs.rate h₀] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_right (hs.product h he r D) (by positivity)).trans ?_)
  rw [mul_right_comm, ← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  have hd' : ((2 * #D:ℕ):ℝ) ≤ C*M := (Nat.cast_le.2 hd).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2) (by positivity)) (by positivity)).trans_eq ?_
  rw [show 1 + 2*η + 3*s + 6*ε = (2 + 3*s + 6*ε) + (-1+2*η) by ring,
    Real.rpow_add hx (2 + 3*s + 6*ε), show 7002 = 2+7000 by rfl, pow_add]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough
end
