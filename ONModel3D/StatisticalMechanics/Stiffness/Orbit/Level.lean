module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Square
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Site
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeWard

/-! The mean of the slope of a plane prediction. It is the mean drift of the field
and its covariance with the first variation of the half energy, minus the same
covariance of the mirror image, continuity/orbit-score.md, section 4, (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open Joint (Compact Test grad bondWeight angle bondSum cur jointField drift variation covariance
  HasSystems HasSpinPair)
open Markov (level mirror reindex)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {b : RealTest}

/-- The first variation is close to the current of a smooth test on the left side. -/
theorem first_near (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (y : SpinSpace N)
    (hb : HasCompactSupport (⇑b)) {P : Scale → Finset LatticeBond} (hP : ∀ r, Covers (P r) r b hb)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in atTop,
      ∫ σ, (first β (Ward.generator T hT) (P r) (angle r b hb) σ +
        jointField β T (magnetization ν) y r (cur (cutField (below η) (grad b))) σ) ^ 2
          ∂ν.toMeasure ≤ ε := by
  have h0 : 0 < β * ‖T‖ ^ 2 + 1 := by positivity
  filter_upwards [halfWeight_near hb (show 0 < ε / (β * ‖T‖ ^ 2 + 1) by positivity)] with η h
  filter_upwards [h] with r hr
  let u := cutField (below η) (grad b)
  have hu (p : LatticeBond) (hp : bondWeight r u p ≠ 0) : p ∈ P r := (hP r).gradient p fun h0 => hp (by
    change tick r * cut (below η) (grad b p.2) _ = 0
    rw [cut_apply (contDiff_below η) (Joint.compact_grad hb p.2), h0, mul_zero, mul_zero])
  have h1 (σ : SpinConfiguration N) : (first β (Ward.generator T hT) (P r) (angle r b hb) σ +
      jointField β T (magnetization ν) y r (cur u) σ) ^ 2 =
        (∑ p ∈ P r, (halfWeight r b p - bondWeight r u p) * current β T p.2 p.1 σ) ^ 2 := by
    rw [first_eq, Joint.jointField_cur]
    have h2 := Joint.bondSum_sub_currentField (β := β) (T := T) (halfWeight r b) hu σ
    change _ = bondSum β T (P r) (fun p => halfWeight r b p - bondWeight r u p) σ ^ 2
    rw [← h2]
    ring
  change ∫ σ, (first β (Ward.generator T hT) (P r) (angle r b hb) σ +
    jointField β T (magnetization ν) y r (cur u) σ) ^ 2 ∂ν.toMeasure ≤ ε
  simp only [h1]
  refine (Twist.integral_currents_sq_le hβ hν hT (P r) _).trans ?_
  have h3 := mul_le_mul_of_nonneg_left (hr (P r)) (show 0 ≤ β * ‖T‖ ^ 2 by positivity)
  refine h3.trans ?_
  rw [mul_div_assoc', div_le_iff₀ h0]
  nlinarith

/-- The mean of the slope of the prediction of a field on the left side. -/
theorem slope_mean_near (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (hb : HasCompactSupport (⇑b))
    {P : Scale → Finset LatticeBond} (hP : ∀ r, Covers (P r) r b hb) {v : Test} (hv : Compact v)
    {d : ℝ} (hd : d < 0) (hl : ∀ i, IsBelow d (v i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in atTop,
      |(∫ σ, condSlope (observed N (level 0 0)) ν.toMeasure
          (first β (Ward.generator T hT) (P r) (angle r b hb))
          (jointField β T (magnetization ν) y r v) (drift β T y r b v) σ ∂ν.toMeasure) -
        (variation (Ward.contact β ν T T 0) ⟪y, T (magnetization ν)⟫_ℝ b v -
          covariance κ c m a v (cur (cutField (below η) (grad b))) +
          covariance κ c m a (Joint.flip (.axis 0) v) (cur (cutField (below η) (grad b))))| ≤ ε := by
  let z := magnetization ν
  let v' := Joint.flip (.axis 0) v
  have hv' : Compact v' := hv.flip _
  let E (w : Test) (r : Scale) : SpinConfiguration N → ℝ := jointField β T z y r w
  have hE (w : Test) (r : Scale) : Continuous (E w r) := Joint.continuous_jointField z y r w
  let L := variation (Ward.contact β ν T T 0) ⟪y, T (magnetization ν)⟫_ℝ b v
  let A := 2 * (covariance κ c m a v v + 1) + 2 * (covariance κ c m a v' v' + 1)
  have cov0 {w : Test} (hw : Compact w) : 0 ≤ covariance κ c m a w w := hS.covariance_nonneg ha hw
  have hA : 0 < A := by linarith [cov0 hv, cov0 hv']
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    Turn.integrable_continuous hF
  have hp {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G) :
      Integrable (fun σ => F σ * G σ) ν.toMeasure := hi (hF.mul hG)
  let δ := (ε / 4) ^ 2 / A
  have hδ : 0 < δ := by positivity
  filter_upwards [first_near hβ hν hT y hb hP hδ] with η hη
  let w := cur (cutField (below η) (grad b))
  have hw : Compact w := compact_cur (compact_cutField _ (Joint.compact_grad hb))
  have s1 {w' : Test} (hw' : Compact w') : ∀ᶠ r in atTop, ∫ σ, E w' r σ * E w' r σ ∂ν.toMeasure ≤
      covariance κ c m a w' w' + 1 :=
    (hS.tendsto_pair ha hw' hw').eventually (eventually_le_nhds (lt_add_one _))
  have s2 := Metric.tendsto_nhds.mp (hS.tendsto_pair ha hv hw) (ε / 4) (by positivity)
  have s3 := Metric.tendsto_nhds.mp (hS.tendsto_pair ha hv' hw) (ε / 4) (by positivity)
  have s4 := (Joint.tendsto_drift hβ hν y b hv (T := T)).eventually
    (eventually_le_nhds (show 0 < (ε / 4) ^ 2 by positivity))
  filter_upwards [hη, s1 hv, s1 hv', s2, s3, s4] with r h1 h2 h3 h4 h5 h6
  let X := first β (Ward.generator T hT) (P r) (angle r b hb)
  have hX : Continuous X := continuous_bondTotal _ 1 _ _
  have hD := Joint.continuous_drift (β := β) (T := T) y r b hv
  have hXl : DependsOn X (Markov.lower 0 0) := dependsOn_first _ _
  have hvl := dependsOn_joint_lower (N := N) (β := β) (z := z) (y := y) hT r hd hl
  have e1 : ∫ σ, condSlope (observed N (level 0 0)) ν.toMeasure X (E v r) (drift β T y r b v) σ
      ∂ν.toMeasure = (∫ σ, drift β T y r b v σ ∂ν.toMeasure) +
        ∫ σ, (E v r σ - E v' r σ) * X σ ∂ν.toMeasure := by
    have i1 : Integrable (fun σ => plain ν (E v r) σ * plain ν X σ) ν.toMeasure := by
      have hb {F : SpinConfiguration N → ℝ} (hF : Continuous F) : ∃ c, ∀ σ, |plain ν F σ| ≤ c :=
        (exists_bound hF).imp fun c h => abs_cond_le h.2
      have hm {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Measurable (plain ν F) :=
        (measurable_cond hF).mono (observed_le N _) le_rfl
      obtain ⟨c, hc⟩ := bounded_mul (hb (hE v r)) (hb hX)
      exact integrable_bounded ((hm (hE v r)).mul (hm hX)) hc
    have hs : Continuous fun σ => drift β T y r b v σ + E v r σ * X σ := hD.add ((hE v r).mul hX)
    have e2 := integral_plain_mul hβ hν (hE v r) hX hvl hXl
    simp only [E, joint_reindex hT] at e2
    have e3 : ∫ σ, condSlope (observed N (level 0 0)) ν.toMeasure X (E v r) (drift β T y r b v) σ
        ∂ν.toMeasure = (∫ σ, cond (observed N (level 0 0)) ν.toMeasure
          (fun σ => drift β T y r b v σ + E v r σ * X σ) σ ∂ν.toMeasure) -
            ∫ σ, plain ν (E v r) σ * plain ν X σ ∂ν.toMeasure :=
      integral_sub (integrable_cond (observed_le N _) hs) i1
    have e4 : ∫ σ, (E v r σ - E v' r σ) * X σ ∂ν.toMeasure =
        (∫ σ, E v r σ * X σ ∂ν.toMeasure) - ∫ σ, E v' r σ * X σ ∂ν.toMeasure := by
      rw [← integral_sub (hp (hE v r) hX) (hp (hE v' r) hX)]
      exact integral_congr_ae (.of_forall fun σ => sub_mul _ _ _)
    rw [e3, integral_cond (observed_le N _) hs, integral_add (hi hD) (hp (hE v r) hX), e4,
      show (∫ σ, plain ν (E v r) σ * plain ν X σ ∂ν.toMeasure) = ∫ σ, E v' r σ * X σ ∂ν.toMeasure
        from e2]
    ring
  let W (σ : SpinConfiguration N) : ℝ := E v r σ - E v' r σ
  have hW : Continuous W := (hE v r).sub (hE v' r)
  have e5 : ∫ σ, W σ * X σ ∂ν.toMeasure = (∫ σ, W σ * (X σ + E w r σ) ∂ν.toMeasure) -
      ((∫ σ, E v r σ * E w r σ ∂ν.toMeasure) - ∫ σ, E v' r σ * E w r σ ∂ν.toMeasure) := by
    have hq : Continuous fun σ => X σ + E w r σ := hX.add (hE w r)
    have hq2 : Integrable (fun σ => E v r σ * E w r σ - E v' r σ * E w r σ) ν.toMeasure :=
      (hp (hE v r) (hE w r)).sub (hp (hE v' r) (hE w r))
    rw [← integral_sub (hp (hE v r) (hE w r)) (hp (hE v' r) (hE w r)), ← integral_sub (hp hW hq) hq2]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [W]
    ring
  have b1 : |∫ σ, W σ * (X σ + E w r σ) ∂ν.toMeasure| ≤ ε / 4 := by
    refine (Twist.abs_integral_mul_le hW (hX.add (hE w r))).trans ?_
    have h7 : ∫ σ, W σ ^ 2 ∂ν.toMeasure ≤ A := by
      have h8 : ∫ σ, W σ ^ 2 ∂ν.toMeasure ≤
          ∫ σ, (2 * (E v r σ * E v r σ) + 2 * (E v' r σ * E v' r σ)) ∂ν.toMeasure := by
        have c1 := hE v r
        have c2 := hE v' r
        refine integral_mono (hi (hW.pow 2)) (hi (by fun_prop)) fun σ => ?_
        simp only [W]
        nlinarith [sq_nonneg (E v r σ + E v' r σ)]
      have c1 : Continuous fun σ => 2 * (E v r σ * E v r σ) := continuous_const.mul ((hE v r).mul (hE v r))
      have c2 : Continuous fun σ => 2 * (E v' r σ * E v' r σ) :=
        continuous_const.mul ((hE v' r).mul (hE v' r))
      rw [integral_add (hi c1) (hi c2), integral_const_mul, integral_const_mul] at h8
      linarith
    rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    refine (Real.sqrt_le_sqrt (mul_le_mul h7 h1 (integral_nonneg fun _ => sq_nonneg _) hA.le)).trans ?_
    rw [show A * δ = (ε / 4) ^ 2 from mul_div_cancel₀ _ hA.ne', Real.sqrt_sq (by positivity)]
  have b2 : |(∫ σ, drift β T y r b v σ ∂ν.toMeasure) - L| ≤ ε / 4 := by
    have h7 : (∫ σ, drift β T y r b v σ ∂ν.toMeasure) - L =
        ∫ σ, (drift β T y r b v σ - L) * 1 ∂ν.toMeasure := by
      simp only [mul_one]
      rw [integral_sub (hi hD) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h7]
    refine (Twist.abs_integral_mul_le (hD.sub continuous_const) continuous_const).trans ?_
    simp only [one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one, mul_one]
    exact (Real.sqrt_le_sqrt h6).trans_eq (Real.sqrt_sq (by positivity))
  rw [Real.dist_eq] at h4 h5
  change |(∫ σ, condSlope (observed N (level 0 0)) ν.toMeasure X (E v r) (drift β T y r b v) σ
    ∂ν.toMeasure) - (L - covariance κ c m a v w + covariance κ c m a v' w)| ≤ ε
  rw [e1, show (∫ σ, (E v r σ - E v' r σ) * X σ ∂ν.toMeasure) = _ from e5]
  have t1 := abs_le.mp b1
  have t2 := abs_le.mp b2
  have t3 := abs_lt.mp h4
  have t4 := abs_lt.mp h5
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
