module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Flow.Branch

/-!
# A polynomial tail bound controls the small-energy part of the expansion
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow

open MeasureTheory Gap.Report

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {a b t u : ℝ}

/-- Testing against a density with bounded moment of order 1+c gives
this estimate by truncation at H^N. -/
def Growth (μ : Measure Ω) (L : (Ω → ℝ) → ℝ) (C H : ℝ) : Prop :=
  ∀ (N : ℕ) {B b : ℝ}, 0 ≤ B → 0 ≤ b → ∀ f, Test f B → energy μ f ≤ b^2 →
    L f ≤ C * ((1/16:ℝ)^N * B + H^N * b)

variable {C H B : ℝ} {L : (Ω → ℝ) → ℝ} {K N : ℕ}

omit [IsProbabilityMeasure μ] in
theorem Growth.small (h : Growth μ L C H) (hH : 0 < H)
    (hk : (8*H)^2 ≤ (K:ℝ)) (hB : 0 ≤ B)
    (hf : Test f (2^N * B)) (he : energy μ f ≤ (K:ℝ)⁻¹ ^ N * B^2) :
    L f ≤ C * (2 * ((1/8:ℝ)^N * B)) := by
  have hi := one_div_le_one_div_of_le (by positivity : 0 < (8*H)^2) hk
  rw [one_div, one_div] at hi
  have hb : energy μ f ≤ (((8*H)⁻¹)^N * B)^2 := by
    refine he.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hi N) (sq_nonneg B)).trans_eq ?_)
    rw [mul_pow _ B, ← pow_mul, mul_comm N, pow_mul]
    simp only [inv_pow]
  refine (h N (by positivity) (by positivity) f hf hb).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, ← mul_assoc (H^N), ← mul_pow,
    show (1:ℝ)/16 * 2 = 1/8 by norm_num,
    show H * (8*H)⁻¹ = 1/8 by field_simp, two_mul]

def Bound (P : Evolution μ) (L : (Ω → ℝ) → ℝ) (t ε : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∀ f, Test f B → L (P.act t f) ≤ ε * B

def ratio (K : ℕ) := ((2:ℝ)*K + 1) / (2*K)

theorem ratio_gt (hk : 0 < K) : 1 < ratio K := by
  rw [ratio, lt_div_iff₀ (by positivity)]
  linarith

variable {P : Evolution μ} {ε : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Bound.later (h : Bound P L t ε) (ht : 0 ≤ t) (hu : t ≤ u) : Bound P L u ε := by
  intro b hb f hf
  have h' := h b hb _ (P.test (sub_nonneg.mpr hu) hf)
  rwa [← P.add ht (sub_nonneg.mpr hu) hf, show t + (u-t) = u by ring] at h'

omit [IsProbabilityMeasure μ] in
theorem Bound.weaken (h : Bound P L t ε) (he : ε ≤ a) : Bound P L t a :=
  fun b hb f hf => (h b hb f hf).trans (mul_le_mul_of_nonneg_right he hb)

theorem step (ht : 0 ≤ t) (hL : Triangle L)
    (h : Growth μ L C H) (hC : 0 < C) (hH : 0 < H)
    (hk : (8*H)^2 ≤ (K:ℝ)) (hn : 0 < N)
    (hs : Bound P L (ratio K * t) (2*C*(1/16)^N)) :
    Bound P L t (2*C*(1/2)^N) := by
  intro B hB f hf
  have hk' : 0 < K := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)
  let δ := t / ((2:ℝ)*K*N)
  have hd : 0 ≤ δ := by unfold δ; positivity
  have he : (2:ℝ)*K*N*δ = t := by unfold δ; field_simp
  have hτ : ((2:ℝ)*K+1)*N*δ = ratio K * t := by unfold δ ratio; field_simp
  rw [← he]
  have hs' (g : Ω → ℝ) (hg : Test g (2^N * B)) :
      L (P.act (((2:ℝ)*K+1)*N*δ) g) ≤ C * (2 * ((1/8:ℝ)^N * B)) := by
    rw [hτ]
    refine (hs _ (by positivity) g hg).trans_eq ?_
    rw [show (1/8:ℝ)=(1/16:ℝ)*2 by norm_num, mul_pow]
    ring
  refine (split_time P hL hd hk' hs' (fun _ => h.small hH hk hB)
    hB (by positivity) hf).trans_eq ?_
  rw [show (1/2:ℝ)=4*(1/8:ℝ) by norm_num, mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Flow
end
