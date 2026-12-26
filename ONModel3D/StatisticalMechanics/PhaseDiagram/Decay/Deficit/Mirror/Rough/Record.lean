module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Size

/-! The absolute estimate for all fixed-depth connected coefficients at a fast record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough

open Finset

variable {B f n g W R k K : ℕ} {ε b s : ℝ} {A : Layout B f} {D : Finset (Tag f n)}

open MeasureTheory
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {M : ℕ} {C η : ℝ}

/-- The power paid before using isolated labels or the two-dimensional count. -/
def exponent (s ε η : ℝ) := 1 + 2*η + 7005*s + 6*ε

theorem Scales.large (hs : Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (hI : Block.Input i j ν M W g C (double i j ν R * (R/W:ℝ)^(1+η)))
    (h₀ : 0 < double i j ν R) (r : Fin n → Fin B) (hd : 2 * #D ≤ M)
    {L : ℝ} (hM : (M:ℝ) ≤ L * (R/W:ℝ)^s) :
    |A.block i j ν R K r D| ≤ (max 1 (196 * cost b * (C*L)^7002) *
      (R/W:ℝ)^(exponent s ε η))^#D * (R/W:ℝ)^#(D ∩ A.except n) := by
  have hx := zero_lt_one.trans_le hs.ratio
  have hb := cost_one (zero_le_one.trans h.shift.one_le)
  have hC := hI.bnd
  refine (hs.block h he hI h₀ r hd).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
  have h₁ : (C*M)^7002 ≤ (C*L)^7002 * ((R/W:ℝ)^s)^7002 := by
    rw [← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hM (by positivity)) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (by positivity)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  rw [← mul_assoc (196 * cost b), mul_assoc (_ * (C*L)^7002), ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_add hx]
  congr 2
  unfold exponent
  push_cast
  ring

theorem record {β : ℝ} (h : Setting β ν i j) (hη : 0 < η) (hη' : η ≤ 0.0001) (b C₀ : ℝ) :
    ∃ P ≥ (1:ℝ), ∀ R : ℕ, IsRecord (double i j ν) (1+η) C₀ R →
      ∀ (g W : ℕ) (s : ℝ), Scales g W R s → ∀ (k K : ℕ) (ε : ℝ), 0 ≤ ε →
      ∀ B f n : ℕ, ((f+n:ℕ):ℝ) ≤ (R/W:ℝ)^s → ∀ A : Layout B f, A.Good g W R k K ε b →
        ∀ (r : Fin n → Fin B) (D : Finset (Tag f n)),
          |A.block i j ν R K r D| ≤ (P * (R/W:ℝ)^(exponent s ε η))^#D *
            (R/W:ℝ)^#(D ∩ A.except n) := by
  obtain ⟨n₀, C, hC, hn₀, hi⟩ := Block.record_input h
    (show 0 ≤ 1+η by linarith) (by linarith) C₀
  refine ⟨max 1 (196 * cost b * (C*((n₀:ℝ)+1))^7002), le_max_left _ _,
    fun R hr g W s hs k K ε he B f n hm A hA r D => ?_⟩
  obtain ⟨M, hM, hd, hg, hu⟩ := hs.size (show 2 ≤ n₀ by omega) hm D
  have hI := hi M hM R (hs.w_one.trans hs.le) hr W hs.w_one hs.le g hg
  exact hs.large hA he hI ((Growth.profile h.state h.ne).double_pos R) r hd hu

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough
end
