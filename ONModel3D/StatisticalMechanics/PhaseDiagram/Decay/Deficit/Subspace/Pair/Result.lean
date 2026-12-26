module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Along

/-! The deterministic correction at order two after the sum over layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal Filter

variable {N : ℕ+} {β η C A b ε : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- The Hilbert--Schmidt estimate for the difference between the two second
cumulants. It is independent of the posterior functional. -/
def Second (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Basis M k b) : Prop :=
  ∀ E, area A R r p (∅ : Finset (Fin 2))
    (correction (state ν.toMeasure) E (signalAt i j ν R) (P.projected (signalAt i j ν R)) ∅) ≤
      (r:ℝ)^(0.01:ℝ)

theorem Mesh.pair_price (M : Mesh A R r p ε)
    (he : (A+2)*(3*ε+4*η) ≤ 0.01)
    (hr : (4*pairCost b C*(6/Real.log 2)) * Real.log r ≤ (r:ℝ)^(0.01:ℝ)) :
    2 * Real.sqrt (((M.B:ℝ)+1) * (pairCost b C * (r:ℝ)^((A+2)*(3*ε+4*η)))) ≤
      (r:ℝ)^(0.01:ℝ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hp : 0 ≤ pairCost b C := by unfold pairCost; positivity
  have ht : 4*((M.B:ℝ)+1)*pairCost b C ≤ (r:ℝ)^(0.01:ℝ) := by
    refine le_trans ?_ hr
    rw [mul_right_comm, mul_assoc _ (6/Real.log 2)]
    exact mul_le_mul_of_nonneg_left M.number (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast (Nat.cast_nonneg r),
    ← mul_assoc, ← mul_assoc, show (2:ℝ)^2 = 4 by norm_num]
  exact exp_mul M.scales.r_pos ht le_rfl (by positivity) (by push_cast; linarith)

theorem second (h : Setting β ν i j) (hη : 0 < η) (hη' : η ≤ 1/20)
    (he : (A+2)*(3*ε+4*η) ≤ 0.01) (C₀ b : ℝ) :
    Along i j ν η C₀ fun R r => ∀ {p : ℤ} {k : ℕ} {M : Mesh A R r p ε}
      (P : Basis M k b), Second i j ν P := by
  obtain ⟨C, _, hh⟩ := pairing h hη hη' C₀
  refine ((Along.radius hh).both (Along.order
    (exp_log (4*pairCost b C*(6/Real.log 2)) (show (0:ℝ) < 0.01 by norm_num)))).mono ?_
  rintro R r ⟨hp, hr⟩ p k M P E
  exact (P.correction_pair h (hp M.whole_range) hη' E).trans (M.pair_price he hr)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
