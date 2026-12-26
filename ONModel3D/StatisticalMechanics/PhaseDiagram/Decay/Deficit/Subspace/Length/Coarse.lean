module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Length.Moment

/-! A high moment bound for the Euclidean length of the projected coarse vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Filter

variable {I Ω : Type} [MeasurableSpace Ω] [Fintype I]
    {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {i j : Fin N} {A ε C b : ℝ} {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- A bound for a fixed multiple of the order in the estimate of the raw
length. The exponent is independent of that multiple. -/
def Length (μ : Measure Ω) (U : I → Ω → ℝ) (r : ℕ) (A : ℝ) (m : ℕ) : Prop :=
  ∀ n ≤ m*r, (∫ σ, squares U σ ^ n ∂μ) ≤ ((r:ℝ)^(2*A+8))^(2*n)

theorem length_of_light (hC : 0 < C) (m : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ {I Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] [Fintype I] {U : I → Ω → ℝ} {A : ℝ},
      (Fintype.card I:ℝ) ≤ (r:ℝ)^(2*A+6) → (∀ i, Light μ (U i) C) → Length μ U r A m := by
  filter_upwards [eventually_ge_atTop 1, exp_const (8 * (m:ℝ) * C)
    (by norm_num : (0:ℝ) < 1)] with r hr hh I Ω _ μ _ _ U A hI hU n hn
  rw [Real.rpow_one] at hh
  have hn' : (n:ℝ) ≤ m*(r:ℝ) := by exact_mod_cast hn
  have h₁ : 8 * (n:ℝ) * C ≤ (r:ℝ)^(2:ℝ) := by
    calc _ ≤ 8 * ((m:ℝ)*r) * C := by gcongr
      _ = 8 * (m:ℝ) * C * r := by ring
      _ ≤ (r:ℝ) * r := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [Real.rpow_two, sq]
  refine (light_squares hU hC n).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [mul_assoc, mul_assoc]
  rw [← mul_assoc (8:ℝ)]
  exact exp_mul hr hI h₁ (by positivity) (by linarith)

theorem basis_length (hC : 0 < C) (hb : 1 ≤ b) (m : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ {A ε : ℝ} {R k : ℕ} {p : ℤ} {M : Mesh A R r p ε}
      (P : Basis M k b) {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N},
      (A+2)*ε ≤ 1/3 → Directions i j ν R C →
      Length ν.toMeasure (P.reading (signalAt i j ν R)) r A m ∧
        Length ν.toMeasure (P.forward (signalAt i j ν R)) r A m := by
  filter_upwards [Basis.rank hb, length_of_light hC m] with r hr h A ε R k p M P N ν i j he hD
  exact ⟨h (hr P he) (P.light hD), h (hr P he) (P.light_forward hD)⟩

theorem Length.coarse {U : I → Ω → ℝ} {μ : Measure Ω} {L : ℕ}
    (h : Length μ U r A (8 * (4000 * (L+1)))) (hr : 1 ≤ r) (hL : 2*A+8 ≤ L) :
    CoarseMoment μ U r L := by
  refine (h (8 * order L r) (by unfold order; exact (mul_assoc _ _ _).ge)).trans ?_
  rw [← mul_assoc, show 2*8 = 16 by decide]
  exact pow_le_pow_left₀ (by positivity)
    ((exp_mono hr hL).trans_eq (Real.rpow_natCast _ _)) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
