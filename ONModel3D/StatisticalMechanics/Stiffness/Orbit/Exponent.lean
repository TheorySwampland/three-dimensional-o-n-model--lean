module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Approximable
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Taylor
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Wave
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Gaussian

/-! The exponential mean of the change of the half energy along a smooth angle has
a Gaussian limit, continuity/orbit-score.md, section 3. The first variation is a
current with weights close to a smooth test, the second concentrates, and the
third is negligible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator)
open Joint (Compact grad div dot bondWeight slope angle bondSum cur covariance HasSystems HasSpinPair
  IsApproximable)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair newtonPair_smul_right)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {b : RealTest}

/-- The change of the half energy has a Gaussian exponential mean in the limit. -/
theorem exists_exponent (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (hb : HasCompactSupport (⇑b))
    {P : Scale → Finset LatticeBond} (hP : ∀ r, Covers (P r) r b hb) : ∃ α : ℝ, ∀ s : ℝ,
      Tendsto (fun r => ∫ σ, Real.exp (halfEnergy β (P r)
        ((rotation (Ward.generator T hT) (angle r b hb)).move s σ) - halfEnergy β (P r) σ)
          ∂ν.toMeasure) atTop (𝓝 (Real.exp (-(α * s ^ 2) / 2))) := by
  obtain ⟨V, hV⟩ := exists_approximable κ c m a hb hP
  obtain ⟨S, hSq⟩ := exists_shareSquare hb hP
  obtain ⟨K, hK, hKt⟩ := eventually_tame b
  obtain ⟨C, L, M, hturn⟩ := exists_isTurn hβ hν hT hK
  let B := Ward.generator T hT
  let A (r : Scale) := angle r b hb
  let e := Ward.contact β ν T T 0
  refine ⟨e * S - V, fun s => ?_⟩
  let X (r : Scale) (σ : SpinConfiguration N) : ℝ :=
    halfEnergy β (P r) ((rotation B (A r)).move s σ) - halfEnergy β (P r) σ
  let Z (r : Scale) (σ : SpinConfiguration N) : ℝ :=
    s * first β B (P r) (A r) σ - s ^ 2 / 2 * (e * shareSquare r b (P r))
  have hF (r : Scale) : Continuous (first β B (P r) (A r)) := continuous_bondTotal B 1 _ _
  have hG (r : Scale) : Continuous (second β B (P r) (A r) (A r)) := continuous_bondTotal B 2 _ _
  have hX (r : Scale) : Continuous (X r) := by
    have h := continuous_bondTotal B 0 (P r) fun e => β * share e
    exact (h.comp ((rotation B (A r)).continuous_right s)).sub h
  have hZ (r : Scale) : Continuous (Z r) := by
    have := hF r
    fun_prop
  let D (r : Scale) := bondBound B * (β * (K * (K * tick r))) * |s| ^ 3
  let q (r : Scale) := ∫ σ, (second β B (P r) (A r) (A r) σ + e * shareSquare r b (P r)) ^ 2
    ∂ν.toMeasure
  have hD : Tendsto D atTop (𝓝 0) := by
    have h := ((((tendsto_tick.const_mul K).const_mul K).const_mul β).const_mul (bondBound B)).mul_const
      (|s| ^ 3)
    simpa using h
  have hq : Tendsto q atTop (𝓝 0) := by
    refine tendsto_zero_of_le (fun r => integral_nonneg fun _ => sq_nonneg _) fun ε hε => ?_
    filter_upwards [second_near hβ hν hT hK hε, hKt K le_rfl] with r h1 h2
    exact h1 b hb (P r) h2
  let d (r : Scale) := 2 * D r ^ 2 + 2 * ((s ^ 2 / 2) ^ 2 * q r)
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := ((hD.pow 2).const_mul 2).add ((hq.const_mul ((s ^ 2 / 2) ^ 2)).const_mul 2)
    simpa using h
  let A₁ := Real.exp (2 * (C * |s| * |s|)) * M (2 * |s|)
  let A₂ := Real.exp (s ^ 2 * (|e| * K)) * M (2 * |s|)
  have hdiff : Tendsto (fun r => (∫ σ, Real.exp (X r σ) ∂ν.toMeasure) -
      ∫ σ, Real.exp (Z r σ) ∂ν.toMeasure) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r => |(1:ℝ)| * (Real.sqrt (d r) * Real.sqrt (2 * (A₁ + A₂)))) atTop (𝓝 0) := by
      have h := ((Real.continuous_sqrt.tendsto 0).comp hd).mul_const (Real.sqrt (2 * (A₁ + A₂)))
      rw [Real.sqrt_zero, zero_mul] at h
      simpa using h
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hKt K le_rfl] with r hr
    have ht := hturn r b hb (P r) hr (hP r).incident
    have h3 (σ : SpinConfiguration N) := ht.regular.taylor
      (mul_nonneg (bondBound_pos B).le (mul_nonneg hβ.le (mul_nonneg hK.le
        (mul_nonneg hK.le (tick_pos r).le)))) (hr.third_le hβ hb B (P r)) s σ
    have hmom := ht.moment (2 * |s|) (by positivity)
    have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
      Turn.integrable_continuous hF
    have hFr := hF r
    have hGr := hG r
    have hXr := hX r
    have hZr := hZ r
    have e1 : ∫ σ, (X r σ - Z r σ) ^ 2 ∂ν.toMeasure ≤ d r := by
      have h4 : ∫ σ, (X r σ - Z r σ) ^ 2 ∂ν.toMeasure ≤ ∫ σ, (2 * D r ^ 2 + 2 * ((s ^ 2 / 2) ^ 2 *
          (second β B (P r) (A r) (A r) σ + e * shareSquare r b (P r)) ^ 2)) ∂ν.toMeasure := by
        refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun σ => ?_
        let u := X r σ - s * first β B (P r) (A r) σ - s ^ 2 / 2 * second β B (P r) (A r) (A r) σ
        let v := s ^ 2 / 2 * (second β B (P r) (A r) (A r) σ + e * shareSquare r b (P r))
        have h5 : u ^ 2 ≤ D r ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h3 σ) 2
        have h6 : X r σ - Z r σ = u + v := by
          simp only [Z, u, v]
          ring
        have h7 : v ^ 2 = (s ^ 2 / 2) ^ 2 * (second β B (P r) (A r) (A r) σ +
          e * shareSquare r b (P r)) ^ 2 := mul_pow _ _ _
        change (X r σ - Z r σ) ^ 2 ≤ 2 * D r ^ 2 + 2 * _
        rw [h6, ← h7]
        nlinarith [sq_nonneg (u - v)]
      rw [integral_add (integrable_const _) (hi (by fun_prop)), integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul] at h4
      exact h4
    have bound {F : SpinConfiguration N → ℝ} {k : ℝ} (hc : Continuous F)
        (hF : ∀ σ, 2 * 1 * F σ ≤ k + 2 * |s| * |first β B (P r) (A r) σ|) :
        ∫ σ, Real.exp (2 * 1 * F σ) ∂ν.toMeasure ≤ Real.exp k * M (2 * |s|) := by
      refine (integral_mono (hi (by fun_prop)) (hi (by fun_prop : Continuous fun σ =>
        Real.exp k * Real.exp (2 * |s| * |first β B (P r) (A r) σ|))) fun σ => ?_).trans ?_
      · rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (hF σ)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hmom (Real.exp_nonneg _)
    have e2 : ∫ σ, Real.exp (2 * 1 * X r σ) ∂ν.toMeasure ≤ A₁ := bound hXr fun σ => by
      have h4 := (le_abs_self _).trans (ht.regular.abs_energy s σ)
      change X r σ ≤ _ at h4
      linarith
    have e3 : ∫ σ, Real.exp (2 * 1 * Z r σ) ∂ν.toMeasure ≤ A₂ := bound hZr fun σ => by
      have h4 : s * first β B (P r) (A r) σ ≤ |s| * |first β B (P r) (A r) σ| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h5 : |shareSquare r b (P r)| ≤ K := by
        rw [shareSquare, abs_of_nonneg (Finset.sum_nonneg fun p _ =>
          mul_nonneg (share_nonneg p) (sq_nonneg _))]
        exact (Finset.sum_le_sum fun p _ => mul_le_of_le_one_left (sq_nonneg _)
          (share_le_one p)).trans (hr.square (P r))
      have h6 : -(e * shareSquare r b (P r)) ≤ |e| * K := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg e)
      have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg s)
      simp only [Z]
      linarith
    have h5 := Joint.abs_integral_exp_sub_le hXr hZr e1 e2 e3
    simpa only [one_mul, Real.norm_eq_abs] using h5
  have hlim : Tendsto (fun r => ∫ σ, Real.exp (Z r σ) ∂ν.toMeasure) atTop
      (𝓝 (Real.exp (-((e * S - V) * s ^ 2) / 2))) := by
    have h1 := hS.tendsto_exp_bondSum hβ hν hT ha hV (-s)
    have h2 := (Real.continuous_exp.tendsto _).comp ((hSq.const_mul e).const_mul (-(s ^ 2 / 2)))
    have h3 := h2.mul h1
    rw [← Real.exp_add] at h3
    have h4 : -(s ^ 2 / 2) * (e * S) + V * (-s) ^ 2 / 2 = -((e * S - V) * s ^ 2) / 2 := by ring
    rw [h4] at h3
    refine h3.congr fun r => ?_
    simp only [Function.comp_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change Real.exp _ * Real.exp _ = Real.exp (s * first β B (P r) (A r) σ - _)
    rw [first_eq, ← Real.exp_add]
    congr 1
    ring
  have h := hdiff.add hlim
  rw [zero_add] at h
  exact h.congr fun r => sub_add_cancel _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
