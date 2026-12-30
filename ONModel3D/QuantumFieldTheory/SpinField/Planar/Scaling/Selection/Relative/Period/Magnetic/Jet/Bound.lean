module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Separate

/-! Uniform boundedness in each real coordinate of the stationary
algebra is equivalent to having a bounded-sequence lift. The lift
preserves a prescribed zero outside any subset of the indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open MvPowerSeries Module BoundedContinuousFunction
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail)

variable {T : Type} {ι X : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ) {x : (ι → ℝ) → X}

def WeakBound {J : Type} [AddCommGroup J] [Module ℝ J] (d : T → J) : Prop :=
  ∀ μ : Dual ℝ J, ∃ C : ℝ, ∀ t, |μ (d t)| ≤ C

theorem sample_linear (hx : AnalyticAt ℝ x 0) (μ : Dual ℝ (Separated.Quotient F M)) :
    ∃ y : X, ∀ L : X →L[ℝ] ℝ, μ (sample F M (L ∘ x)) = L y := by
  let ν := μ.comp (Separated.project F M).toLinearMap
  refine ⟨probe (read F M) M ν x 1,fun L => ?_⟩
  rw [probe_eval (read_tail F M) ν hx,mul_one]
  rfl

theorem weakBound_sample (hx : AnalyticAt ℝ x 0) (v : T → X →L[ℝ] ℝ)
    (hv : ∀ t, ‖v t‖ ≤ 1) :
    WeakBound (fun t => sample F M (v t ∘ x)) := by
  intro μ
  obtain ⟨y,hy⟩ := sample_linear F M hx μ
  refine ⟨‖y‖,fun t => ?_⟩
  rw [hy,← Real.norm_eq_abs]
  exact ((v t).le_of_opNorm_le (hv t) y).trans_eq (one_mul _)

variable {F M} [TopologicalSpace T] [DiscreteTopology T]

theorem WeakBound.lift {d : T → Separated.Quotient F M} (h : WeakBound d) :
    ∃ x : (ι → ℝ) → T →ᵇ ℝ, AnalyticAt ℝ x 0 ∧
      (∀ t, sample F M (fun z => x z t) = d t) ∧ ∀ t, d t = 0 → ∀ z, x z t = 0 := by
  obtain ⟨k,c,g,hg,he⟩ := coordinates F M
  choose C hC using fun i => h (c i).read
  let a := fun i => ofNormedAddCommGroupDiscrete (fun t => (c i).read (d t)) (C i) (hC i)
  let f := fun z => ∑ i, g i z • a i
  have hf (z) (t) : f z t = ∑ i, g i z * (c i).read (d t) := by
    change evalCLM ℝ t (∑ i, g i z • a i) = _
    simp only [map_sum,map_smul]
    rfl
  refine ⟨f,Finset.analyticAt_fun_sum _ fun i _ => (hg i).smul analyticAt_const,?_,?_⟩
  · intro t
    simp_rw [hf]
    exact he (d t)
  · intro t ht z
    simp [hf,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
