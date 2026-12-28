module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Tail

/-! From fixed end-component pair tests and collar tails to an exponent strictly greater than two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open WallGate
variable {σ C K P : ℝ} {t L : ℕ}

/-- Under each end record the probability of four specified connections is
bounded by the product of the four one-pair prices, with a factor two for
each possible extra merger. -/
def Joint : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L → ∀ δ : ℝ, 0 ≤ δ →
    Angle.UniformCross (window t L) (first t L) (last t L) δ →
    PairEstimate (punctured t (4 * L)) (window t L) (64 * t) L (2 * δ)

/-- A single geometric tail rate suffices uniformly for the four counts. -/
def CollarTail (P : ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L →
    Tail (punctured t (4 * L)) (window t L) (64 * t) L P

private theorem short_bound (hσ : 0 ≤ σ)
    (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L) (hs : (L : ℝ) < 1024 * K * t) :
    failure t L ≤ (max (1024 * K) 1) ^ σ * ((t : ℝ) / L) ^ σ := by
  have hK : 0 < max (1024 * K) 1 := zero_lt_one.trans_le (le_max_right _ _)
  rw [← Real.mul_rpow hK.le (by positivity), ← mul_div_assoc]
  refine (failure_le_one t L).trans (Real.one_le_rpow ?_ hσ)
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < L by omega) : 0 < (L : ℝ)), one_mul]
  exact hs.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem bandBound (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : Joint) (htail : CollarTail P) (hP : 0 ≤ P) : BandBound (σ * 4) := by
  let D := C * (1024 : ℝ) ^ σ
  let U := (max (1024 * K) 1) ^ (σ * 4)
  let V := 2 * P * (2 * D) ^ 4
  have hU : 0 < U := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_right _ _)) _
  refine ⟨max U V, hU.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop 1, hj, htail] with t ht hj' htail' L hL
  by_cases hfar : 1024 * K * t ≤ L
  · have hr := strict_power hp (by linarith) hC ht hL hfar
    have hb := (hj' L hL _ (by positivity) hr).of_tail
      (htail' L hL) hP (by omega) hL
    refine hb.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_right U V)
        (by positivity : 0 ≤ ((t : ℝ) / L) ^ (σ * 4))))
    have he : ((t : ℝ) / L) ^ (σ * 4) = (((t : ℝ) / L) ^ σ) ^ 4 := by
      simpa using Real.rpow_mul_natCast (by positivity : 0 ≤ (t : ℝ) / L) σ 4
    rw [he]
    dsimp only [V, D]
    ring
  · exact (short_bound (σ := σ * 4) (by linarith) ht hL (not_le.mp hfar)).trans
      (mul_le_mul_of_nonneg_right (le_max_left U V) (by positivity))

theorem exists_bandBound (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : Joint) (htail : CollarTail P) (hP : 0 ≤ P) :
    ∃ a : ℝ, 2 < a ∧ BandBound a :=
  ⟨σ * 4, by linarith, bandBound hp hσ hC hj htail hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
