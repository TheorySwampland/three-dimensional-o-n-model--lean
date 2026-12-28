module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Integrated
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Smoothness at the diameter center and growth at the two ends.
The logarithmic profile of a physical window needs no uniform bound
on higher derivatives for the scalar weight construction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set
open scoped Topology ContDiff

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η : ℝ} {w v F : ℝ → ℝ}

theorem Decays.continuous_square (hv : Decays v) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) : Continuous (square (axialSpectrum μ) v) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨B, hi, hb⟩ := hv.dominate hg hν hS hp hμ (s - 1)
  apply continuousAt_of_dominated (F := fun t x => v (t + Real.log x)) _ _ hi
  · exact ae_of_all _ fun x => (hv.continuous.comp (continuous_id.add continuous_const)).continuousAt
  · exact Eventually.of_forall fun t => (hv.integrable hg hν hS hp hμ t).aestronglyMeasurable
  filter_upwards [Ici_mem_nhds (sub_lt_self s one_pos)] with t ht
  exact hb.mono fun _ h => h t ht

theorem SmoothWindow.profile_smooth (hw : SmoothWindow w) (hg : Growth ν η)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) : ContDiff ℝ 2 (profile (axialSpectrum μ) w) := by
  have hq (v : ℝ → ℝ) (hv : Decays v) : Continuous (quotient w v μ) :=
    (hv.continuous_square hg hν hS hp hμ).div
      (hw.test.continuous_square hg hν hS hp hμ)
      (fun t => ((hw.spectrum hg hν hS hp hμ).square_pos t).ne')
  have hc := hw.curvature hg hν hS hp hμ
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv,
    contDiff_one_iff_deriv]
  refine ⟨(hw.density hg hν hS hp hμ).diff, by simp, fun t => (hc t).differentiableAt, ?_⟩
  rw [show deriv (deriv (profile (axialSpectrum μ) w)) =
      fun t => quotient w (deriv (deriv w)) μ t - quotient w (deriv w) μ t ^ 2 from
    funext fun t => (hc t).deriv]
  exact (hq _ hw.second).sub ((hq _ hw.first).pow 2)

private theorem past_upper (h : Density F) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ≤ s, Real.exp (F x) ≤ B := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h.decay.eventually_lt_const one_pos)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (h.diff.continuous.rexp.continuousOn (s := Icc a s))
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), fun x hx => ?_⟩
  rcases le_total x a with h₁ | h₁
  · exact (ha x h₁).le.trans (le_max_left _ _)
  exact (hB (mem_image_of_mem _ ⟨h₁, hx⟩)).trans (le_max_right _ _)

/-- The same two exponents control every real displacement of a
fixed observation. -/
theorem Density.mode_bound (h : Density F) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, Real.exp (F (s + v) - F s - 3 * v) ≤
      C * (Real.exp (-v) + (Real.exp (-v)) ^ 3) := by
  obtain ⟨B, hb, hB⟩ := past_upper h s
  let C := max 1 (B / Real.exp (F s))
  have h₁ : 1 ≤ C := le_max_left _ _
  have hc := zero_lt_one.trans_le h₁
  refine ⟨C, hc, fun v => ?_⟩
  rcases le_total 0 v with hv | hv
  · have hm : Monotone (fun t => 2 * t - F t) := by
      have hd (t : ℝ) : HasDerivAt (fun y => 2*y-F y) (2 - deriv F t) t := by
        simpa using! (((hasDerivAt_id' t).const_mul 2).sub (h.diff t).hasDerivAt)
      exact monotone_of_hasDerivAt_nonneg hd (fun t => sub_nonneg.mpr (h.upper t))
    have ht := hm (le_add_of_nonneg_right hv : s ≤ s + v)
    apply le_trans (b := Real.exp (-v))
    · exact Real.exp_le_exp.mpr (by dsimp only at ht; linarith)
    exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (by positivity) h₁)
  rw [show F (s + v) - F s - 3 * v = F (s + v) - F s + 3 * (-v) by ring,
    Real.exp_add, Real.exp_sub]
  have he : Real.exp (3 * -v) = Real.exp (-v) ^ 3 := by simpa using Real.exp_natCast_mul 3 (-v)
  rw [he]
  exact mul_le_mul ((div_le_div_of_nonneg_right (hB _ (add_le_of_nonpos_right hv))
    (Real.exp_pos _).le).trans (le_max_right _ _)) (le_add_of_nonneg_left (by positivity))
    (by positivity) hc.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
