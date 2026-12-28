module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Flow.Difference

/-!
# Binary expansion by successful time shifts and small differences
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow

open MeasureTheory Gap.Report

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {a b t u : ℝ}

/-- Only this scalar triangle inequality is needed from the discrepancy
between two report laws. -/
def Triangle (L : (Ω → ℝ) → ℝ) : Prop :=
  ∀ {a b f g}, Test f a → Test g b → L f ≤ L g + L (f-g)

variable {L : (Ω → ℝ) → ℝ} {B D : ℝ} {K N : ℕ}

/-- The expansion has a fixed target time 2NKt. The index i counts
advances by t and j counts differences. Each difference has already
paid for its own Kt of smoothing. -/
theorem branches (P : Evolution μ) (hL : Triangle L)
    (ht : 0 ≤ t) (hk : 0 < K)
    (hs : ∀ f, Test f (2^N * B) →
      L (P.act (((2:ℝ)*K+1)*N*t) f) ≤ D)
    (hd : ∀ f, Test f (2^N * B) → energy μ f ≤ (K:ℝ)⁻¹ ^ N * B^2 → L f ≤ D)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (m i j : ℕ) (h : i+j+m = 2*N) (hi : i ≤ N) (hj : j ≤ N)
    (hf : Test f (2^j * B)) (he : energy μ (P.act ((j:ℝ)*K*t) f) ≤ (K:ℝ)⁻¹ ^ j * B^2) :
    L (P.act (((2:ℝ)*K*N+i)*t) f) ≤ 2^m * D := by
  have hstop (j : ℕ) (hj : j ≤ N) {g : Ω → ℝ} (hg : Test g (2^j * B))
      (m : ℕ) : L (P.act (((2:ℝ)*K*N+N)*t) g) ≤ 2^m * D := by
    have hb : 2^j * B ≤ (2:ℝ)^N * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB
    rw [show (2:ℝ)*K*N+N = (2*K+1)*N by ring]
    exact (hs _ ⟨hg.1,fun x => (hg.2 x).trans hb⟩).trans
      (le_mul_of_one_le_left hD (one_le_pow₀ (by norm_num)))
  induction m generalizing i j f with
  | zero =>
    have : i = N := by omega
    subst i
    exact hstop j hj hf 0
  | succ m ih =>
    by_cases hei : i = N
    · subst i
      exact hstop j hj hf (m+1)
    by_cases hej : j = N
    · subst j
      have ht' : 0 ≤ ((2:ℝ)*K*N+i)*t := by positivity
      refine (hd _ (P.test ht' hf) ?_).trans
        (le_mul_of_one_le_left hD (one_le_pow₀ (by norm_num)))
      have htime : ((2:ℝ)*K*N+i)*t = ((K:ℝ)*N+i)*t + (N:ℝ)*K*t := by ring
      rw [htime,P.add (by positivity) (by positivity) hf]
      exact (P.contract (by positivity) (P.test (by positivity) hf)).trans he
    let v := ((2:ℝ)*K*N+i)*t
    have hv : 0 ≤ v := by unfold v; positivity
    have hu : 0 ≤ (j:ℝ)*K*t := by positivity
    have hstep : Test (f-P.act t f) (2^(j+1)*B) := by
      have ht' := difference hf (P.test ht hf)
      rwa [show (2:ℝ)^(j+1)*B = 2^j*B + 2^j*B by rw [pow_succ]; ring]
    have hh : energy μ (P.act (((j+1:ℕ):ℝ)*K*t) (f-P.act t f)) ≤
        (K:ℝ)⁻¹ ^ (j+1) * B^2 := by
      rw [show ((j+1:ℕ):ℝ)*K*t = K*t + (j:ℝ)*K*t by push_cast; ring,
        P.add (by positivity) hu hstep, P.sub hu hf (P.test ht hf),
        ← P.add hu ht hf, add_comm _ t, P.add ht hu hf, pow_succ', mul_assoc (K:ℝ)⁻¹]
      exact (P.difference_bound ht (P.test hu hf) hk).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
    have h₁ := ih (i+1) j (by omega) (by omega) hj hf he
    have h₂ := ih i (j+1) (by omega) hi (by omega) hstep hh
    rw [show ((2:ℝ)*K*N+((i+1:ℕ):ℝ))*t = v+t by unfold v; push_cast; ring] at h₁
    rw [P.sub hv hf (P.test ht hf), ← P.add hv ht hf] at h₂
    refine (hL (P.test hv hf) (P.test (add_nonneg hv ht) hf)).trans
      ((add_le_add h₁ h₂).trans_eq ?_)
    rw [pow_succ]
    ring

theorem split_time (P : Evolution μ) (hL : Triangle L)
    (ht : 0 ≤ t) (hk : 0 < K)
    (hs : ∀ f, Test f (2^N * B) →
      L (P.act (((2:ℝ)*K+1)*N*t) f) ≤ D)
    (hd : ∀ f, Test f (2^N * B) → energy μ f ≤ (K:ℝ)⁻¹ ^ N * B^2 → L f ≤ D)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hf : Test f B) :
    L (P.act ((2:ℝ)*K*N*t) f) ≤ 4^N * D := by
  have he : energy μ (P.act (((0:ℕ):ℝ)*K*t) f) ≤ (K:ℝ)⁻¹ ^ (0:ℕ) * B^2 := by
    simpa only [Nat.cast_zero, zero_mul, P.zero hf, pow_zero, one_mul] using energy_bound hf μ
  have h := branches P hL ht hk hs hd hB hD (2*N) 0 0 (by omega) (by omega) (by omega)
    (by simpa only [pow_zero, one_mul] using hf) he
  simpa only [Nat.cast_zero,add_zero,pow_mul,show (2:ℝ)^2=4 by norm_num] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow
end
