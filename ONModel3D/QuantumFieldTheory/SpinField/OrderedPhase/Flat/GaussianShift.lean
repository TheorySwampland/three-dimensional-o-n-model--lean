module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianDomination
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMoment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Translation invariance of all mixed moments in arbitrary normalizations of
the field, as needed for the one-step flat limits of large-charge/exponent.md.
Rounding a displacement to the lattice changes a compact window by a small
multiple of one fixed bump, so slotwise domination controls the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation
open Critical (RealTest MomentFamily RepresentsMoments componentTest projectTest
  HasPositiveSpinMoments)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {M : MomentFamily N} {n : ℕ} {R : ℕ → Scale} {s : ℕ → ℝ}

/-- One nonnegative window dominates the indicator of a given ball. -/
theorem exists_dominating_window (L : ℝ) : ∃ χ : RealTest, HasCompactSupport (⇑χ) ∧
    (∀ y, 0 ≤ χ y) ∧ ∀ y : Point 2, ‖y‖ ≤ L → χ y = 1 := by
  let b : ContDiffBump (0 : Point 2) := ⟨|L| + 1,|L| + 2,by positivity,by linarith⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff,b.hasCompactSupport,
    fun y => b.nonneg' y,fun y hy => b.one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hy.trans ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))

theorem mixedMoment_smul (μ : FieldLaw N) (c : Fin n → ℝ) (f : Fin n → SpinTest N) :
    mixedMoment μ (fun i => c i • f i) = (∏ i, c i) * mixedMoment μ f := by
  simp only [mixedMoment,map_smul,smul_eq_mul,Finset.prod_mul_distrib,integral_const_mul]

/-- Expand a sum in every slot. -/
theorem mixedMoment_add_univ
    (hi : ∀ f : Fin n → SpinTest N, Integrable (fun ω : Field N => ∏ i, ω (f i)) μ.toMeasure)
    (f g : Fin n → SpinTest N) :
    mixedMoment μ (fun i => f i + g i) =
      ∑ t : Finset (Fin n), mixedMoment μ (t.piecewise f g) := by
  have he (ω : Field N) : ∏ i, ω (f i + g i) =
      ∑ t : Finset (Fin n), ∏ i, ω (t.piecewise f g i) := by
    have h := (MultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).map_add_univ
      (fun i => ω (f i)) (fun i => ω (g i))
    simp only [MultilinearMap.mkPiAlgebra_apply,Pi.add_apply,← map_add] at h
    refine h.trans (Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_)
    by_cases hx : i ∈ t <;> simp [hx]
  simp only [mixedMoment,he]
  exact integral_finsetSum _ fun t _ => hi _

theorem spatialShift_component (u : Point 2) (i : Fin N) (f : RealTest) :
    spatialShift u (componentTest i f) = componentTest i (f.compSubConstCLM ℝ (-u)) := by
  apply SchwartzMap.ext
  intro x
  rw [spatialShift,SchwartzMap.compSubConstCLM_apply,Critical.componentTest_apply,
    Critical.componentTest_apply,SchwartzMap.compSubConstCLM_apply]

theorem component_smul (i : Fin N) (c : ℝ) (f : RealTest) :
    componentTest i (c • f) = c • componentTest i f :=
  (directionTest (EuclideanSpace.single i (1 : ℝ))).map_smul c f

theorem component_sub (i : Fin N) (f g : RealTest) :
    componentTest i (f - g) = componentTest i f - componentTest i g :=
  (directionTest (EuclideanSpace.single i (1 : ℝ))).map_sub f g

theorem abs_le_component (i : Fin N) (f : RealTest) (x : Point 2) :
    |f x| ≤ SchwartzMap.seminorm ℝ 0 0 (componentTest i f) := by
  have h := SchwartzMap.norm_le_seminorm ℝ (componentTest i f) x
  rwa [Critical.componentTest_apply,norm_smul,PiLp.norm_single,norm_one,mul_one,
    Real.norm_eq_abs] at h

/-- Replacing any nonempty set of slots by vanishing dominated windows removes the moment. -/
theorem tendsto_piecewise_zero (hp : HasPositiveSpinMoments ν)
    (hl : HasFieldLimit atTop (fun k => ν.map (fun σ => s k • fluctuation 0 (R k) σ)) μ)
    (l : Fin n → Fin N) {χ : RealTest} (hχ : HasCompactSupport (⇑χ))
    (d : ℕ → Fin n → RealTest) (g : Fin n → RealTest) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (C : ℝ) (hd : ∀ k i x, |d k i x| ≤ ε k * χ x) (hg : ∀ i x, |g i x| ≤ C * χ x)
    {t : Finset (Fin n)} (ht : t.Nonempty) :
    Tendsto (fun k => mixedMoment (ν.map (fun σ => s k • fluctuation 0 (R k) σ))
      (t.piecewise (fun i => componentTest (l i) (d k i)) (fun i => componentTest (l i) (g i))))
      atTop (𝓝 0) := by
  let c (k : ℕ) (i : Fin n) : ℝ := if i ∈ t then ε k else C
  have hc : Tendsto (fun k => ∏ i, c k i) atTop (𝓝 0) := by
    have h := tendsto_finsetProd (Finset.univ : Finset (Fin n)) (f := fun i k => c k i)
      (a := fun i => if i ∈ t then 0 else C) (x := atTop) fun i _ => by
        by_cases hi : i ∈ t
        · simpa only [c,hi,ite_true] using hε
        · simpa only [c,hi,ite_false] using tendsto_const_nhds
    obtain ⟨i,hi⟩ := ht
    rwa [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])] at h
  have hb := (hc.mul (hl.2 n (fun i => componentTest (l i) χ)).2.2).abs
  rw [zero_mul,abs_zero] at hb
  refine squeeze_zero_norm (fun k => ?_) hb
  have he : t.piecewise (fun i => componentTest (l i) (d k i))
      (fun i => componentTest (l i) (g i)) =
      fun i => componentTest (l i) (t.piecewise (d k) g i) := by
    funext i
    by_cases hi : i ∈ t <;> simp [hi]
  have h := abs_mixedMoment_le_at_scale hp (R k) (s k) l (t.piecewise (d k) g)
    (fun i => c k i • χ) (fun i => hχ.smul_left (f := fun _ => c k i)) fun i x => by
      by_cases hi : i ∈ t
      · simpa [c,hi] using hd k i x
      · simpa [c,hi] using hg i x
  simp only [component_smul] at h
  rw [he,Real.norm_eq_abs,← mixedMoment_smul]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
