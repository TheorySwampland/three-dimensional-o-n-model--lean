module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Direction
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Level
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Sheet
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Even

/-! The plane prediction of the current without its spin part. Its slope along a
smooth wave converges in probability to the limit of the means. The current is
approximated by the first variation of the half energy in an even direction, the
spin by a spin field on the other side, continuity/orbit-score.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator difference)
open Joint (Compact Test grad div dot bondWeight slope sampleNorm angle cur spin jointField spinField
  drift variation covariance residual HasSystems HasSpinPair)
open Markov (level)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair newtonPair_smul_left
  newtonPair_smul_right negativeLaplace)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

section Mean

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {l : Filter ι}

theorem integral_abs_le_sqrt {F : Ω → ℝ} (hF : Measurable F) (hb : ∃ c, ∀ ω, |F ω| ≤ c) :
    ∫ ω, |F ω| ∂ν ≤ Real.sqrt (∫ ω, F ω ^ 2 ∂ν) := by
  obtain ⟨c, hc⟩ := hb
  have i1 : Integrable (fun ω => |F ω|) ν := (integrable_bounded hF hc).abs
  have i2 : Integrable (fun ω => F ω ^ 2) ν :=
    integrable_bounded (c := c ^ 2) (hF.pow_const 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc ω) 2
  refine Real.le_sqrt_of_sq_le ?_
  set M := ∫ ω, |F ω| ∂ν
  have h1 : ∫ ω, (2 * M * |F ω| - M ^ 2) ∂ν ≤ ∫ ω, F ω ^ 2 ∂ν :=
    integral_mono ((i1.const_mul _).sub (integrable_const _)) i2 fun ω => by
      change 2 * M * |F ω| - M ^ 2 ≤ F ω ^ 2
      rw [← sq_abs (F ω)]
      nlinarith [sq_nonneg (M - |F ω|)]
  rw [integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h1
  linarith

/-- Convergence in mean square gives convergence in probability. -/
theorem inProb_of_sq {Z : ι → Ω → ℝ} {c : ℝ} (hZ : ∀ i, Measurable (Z i))
    (hb : ∀ i, ∃ c, ∀ ω, |Z i ω| ≤ c)
    (h : Tendsto (fun i => ∫ ω, (Z i ω - c) ^ 2 ∂ν) l (𝓝 0)) : InProb ν l Z c := by
  have h0 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h0
  refine inProb_of_le (.of_forall fun i => ?_) h0
  have hb' : ∃ d, ∀ ω, |Z i ω - c| ≤ d := (hb i).imp' (· + |c|) fun d hd ω =>
    (abs_sub _ _).trans (add_le_add (hd ω) le_rfl)
  have hm := (hZ i).sub_const c
  refine le_trans (integral_mono (integrable_min hm) ?_ fun ω => min_le_right _ _)
    (integral_abs_le_sqrt hm hb')
  obtain ⟨d, hd⟩ := hb'
  exact (integrable_bounded hm hd).abs

end Mean

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {b g : RealTest}

theorem eventually_square (g : RealTest) : ∀ᶠ r : Scale in atTop,
    ∀ P : Finset LatticeBond, ∑ p ∈ P, bondWeight r (slope r g) p ^ 2 ≤
      2 * dot (grad g) (grad g) + 1 := by
  have h2 := (tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    (Joint.tendsto_slope_norm g i).pow 2).const_mul
      (17 * QuantumFieldTheory.SpinField.OrderedPhase.sampleConstant)
  simp only [zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero] at h2
  filter_upwards [eventually_ge_atTop (⟨1, one_pos⟩ : Scale),
    h2.eventually (eventually_le_nhds (show (0:ℝ) < 1 / 4 by norm_num)),
    (Joint.tendsto_sampleEnergy (grad g)).eventually
      (eventually_le_nhds (lt_add_of_pos_right _ (show (0:ℝ) < 1 / 4 by norm_num)))] with r h3 h4 h5 P
  have h6 := (sum_sq_weight_le h3 (slope r g - grad g) P).trans h4
  have h7 := (sum_sq_weight_le_energy r (grad g) P).trans h5
  have h8 : ∑ p ∈ P, bondWeight r (slope r g) p ^ 2 ≤ ∑ p ∈ P,
      (2 * bondWeight r (slope r g - grad g) p ^ 2 + 2 * bondWeight r (grad g) p ^ 2) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [bondWeight_sub]
    nlinarith [sq_nonneg (bondWeight r (slope r g) p - 2 * bondWeight r (grad g) p)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h8
  linarith

/-- The first variation does not depend on the set of bonds. -/
theorem first_congr (B : Generator N) {P Q : Finset LatticeBond} {a : Site →₀ ℝ}
    (hP : incidentBonds a.support ⊆ P) (hQ : incidentBonds a.support ⊆ Q) :
    first β B P a = first β B Q a := by
  have h (e : LatticeBond) (he : e ∉ incidentBonds a.support) :
      next 0 a (fun e => β * share e) e = 0 := by
    rw [mem_incident, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at he
    rw [next, difference, he.1, he.2, sub_zero, mul_zero, mul_zero]
  funext σ
  rw [first, first, ← bondTotal_subset hP (fun e _ he => h e he), ← bondTotal_subset hQ fun e _ he => h e he]

theorem joint_add (z : SpinSpace N) (r : Scale) (v w : Test) (σ : SpinConfiguration N) :
    jointField β T z y r (v + w) σ = jointField β T z y r v σ + jointField β T z y r w σ :=
  (Joint.jointLinear β T z y r σ).map_add v w

/-- All even moments of a joint field are bounded at large scales. -/
theorem exists_moment_bound (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) {v : Test}
    (hv : Compact v) (n : ℕ) : ∃ J : ℝ, 0 < J ∧ ∀ᶠ r in atTop,
      ∫ σ, jointField β T (magnetization ν) y r v σ ^ n ∂ν.toMeasure ≤ J := by
  have h := hS.tendsto_moment ha hv n
  set I := ∫ x, x ^ n ∂ProbabilityTheory.gaussianReal 0 (Joint.variance κ c m a v)
  exact ⟨|I| + 1, by positivity, h.eventually (eventually_le_nhds
    ((le_abs_self I).trans_lt (lt_add_one _)))⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
