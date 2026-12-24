module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Variation
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Balance
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Reading
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Bound

/-! Rotations by smooth angles of the size `R^(-1/2)`. The half energy and the full
energy have uniformly bounded variations and exponential moments, so these
rotations are turns, continuity/orbit-score.md, section 3. The first variation in a
second direction is a reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator difference)
open Joint (bondWeight slope sampleNorm angle bondSum)
open Markov (level lower)
open CenterPlane (observed)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale sampleConstant sampleConstant_pos)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β K : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {r : Scale} {b g : RealTest} {P : Finset LatticeBond}

/-- Rotations by tame angles are turns, with uniform constants. -/
theorem exists_isTurn (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hK : 0 < K) :
    ∃ (C L : ℝ) (M : ℝ → ℝ), ∀ (r : Scale) (b : RealTest) (hb : HasCompactSupport (⇑b))
      (P : Finset LatticeBond), IsTame r b K → incidentBonds (angle r b hb).support ⊆ P →
        IsTurn (observed N (level 0 0)) ν.toMeasure (rotation (Ward.generator T hT) (angle r b hb))
          (halfEnergy β P) (first β (Ward.generator T hT) P (angle r b hb))
          (second β (Ward.generator T hT) P (angle r b hb) (angle r b hb))
          (third β (Ward.generator T hT) P (angle r b hb) (angle r b hb))
          (fullEnergy N β (angle r b hb)) C L M := by
  obtain ⟨M, hM⟩ := exists_exp_moment hβ hν hT hK
  let B := Ward.generator T hT
  let C := bondBound B * (β * K)
  refine ⟨C, Real.exp C * M 1, M, fun r b hb P hr hP => ?_⟩
  have hreg := hr.regular hb hβ B (fun e => abs_share_le hβ e) P
  refine ⟨fun t => measurable_rotation B _ _ t, hreg, fun s hs => ?_,
    isBalanced_half hβ hν hP continuous_const (fun _ _ _ => rfl), continuous_fullEnergy β _,
    fun t F hF _ => integral_rotation hν.gibbs B _ t hF, fun t ht => ?_⟩
  · simp only [first_eq, abs_neg]
    exact hM (tick r) P _ (tick_pos r) hr.half_single (hr.half_square P) (hr.half_total P) s hs
  · let I := incidentBonds (angle r b hb).support
    have h1 : fullEnergy N β (angle r b hb) = bondTotal B 0 I fun _ => β := by
      funext σ
      rw [fullEnergy_apply B, Finset.mul_sum]
      rfl
    have h2 := hr.regular hb hβ B (c := fun _ => β) (fun _ => (abs_of_pos hβ).le) I
    have h3 (σ : SpinConfiguration N) : bondTotal B 1 I (next 0 (angle r b hb) fun _ => β) σ =
        -bondSum β T I (bondWeight r (slope r b)) σ := by
      rw [← bondTotal_one hT]
      refine bondTotal_congr (fun e _ => ?_) 1 σ
      rw [next, difference_angle, slopeSign]
      norm_num
    have h4 := hM (tick r) I _ (tick_pos r) hr.single (hr.square I) (hr.total I) 1 zero_le_one
    have hC : 0 ≤ C := (mul_pos (bondBound_pos B) (mul_pos hβ hK)).le
    rw [h1]
    have hc : Continuous fun σ => bondSum β T I (bondWeight r (slope r b)) σ :=
      Joint.continuous_bondSum I _
    refine (integral_mono (Turn.integrable_continuous ?_) (Turn.integrable_continuous
      (by fun_prop : Continuous fun σ => Real.exp C * Real.exp (1 * |bondSum β T I
        (bondWeight r (slope r b)) σ|))) fun σ => ?_).trans (le_of_eq_of_le (integral_const_mul _ _)
          (mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg C)))
    · exact (((h2.first.base.comp ((rotation B (angle r b hb)).continuous_right t)).sub
        h2.first.base).neg).rexp
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ((h2.abs_energy t σ).trans ?_))
      rw [h3, abs_neg, one_mul]
      have h5 := abs_nonneg (bondSum β T I (bondWeight r (slope r b)) σ)
      have h6 : C * |t| ≤ C := mul_le_of_le_one_right hC ht
      refine (mul_le_of_le_one_right (add_nonneg h5 (mul_nonneg hC (abs_nonneg t))) ht).trans ?_
      linarith

/-- The first variation in a second direction is a reading. The energy and the
variation may use different sets of bonds. -/
theorem exists_isReading_first (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (K : ℝ) :
    ∃ L : ℝ, ∀ (r : Scale) (b g : RealTest) (hb : HasCompactSupport (⇑b))
      (hg : HasCompactSupport (⇑g)) (I P : Finset LatticeBond), IsTame r b K →
        (∀ P : Finset LatticeBond, ∑ p ∈ P, bondWeight r (slope r g) p ^ 2 ≤ K) →
        incidentBonds (angle r b hb).support ⊆ I →
          IsReading (observed N (level 0 0)) ν.toMeasure (rotation (Ward.generator T hT) (angle r b hb))
            (halfEnergy β I) (first β (Ward.generator T hT) P (angle r g hg))
            (second β (Ward.generator T hT) P (angle r g hg) (angle r b hb))
            (third β (Ward.generator T hT) P (angle r g hg) (angle r b hb)) L := by
  let B := Ward.generator T hT
  refine ⟨max (bondBound B * (β * K)) (β * ‖T‖ ^ 2 * K), fun r b g hb hg I P hr hr' hI => ?_⟩
  have h1 (σ : SpinConfiguration N) := hr.total_two hb hβ hr' hg B (fun e => abs_share_le hβ e) P σ
  refine ⟨⟨hasSlope_bondTotal (by norm_num) P _, hasSlope_bondTotal (by norm_num) P _,
    fun σ => (h1 σ).1.trans (le_max_left _ _), fun σ => (h1 σ).2.trans (le_max_left _ _)⟩, ?_,
    isBalanced_half hβ hν hI (continuous_bondTotal B 1 P _) (dependsOn_first B _)⟩
  simp only [first_eq, neg_sq]
  refine ((Twist.integral_currents_sq_le hβ hν hT P _).trans ?_).trans (le_max_right _ _)
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun p _ => ?_) (hr' P))
    (by positivity)
  rw [← sq_abs, ← sq_abs (bondWeight _ _ _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_halfWeight_le r g p) 2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
