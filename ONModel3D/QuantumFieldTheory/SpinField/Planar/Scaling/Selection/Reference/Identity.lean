module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column
import Mathlib.Analysis.Analytic.Uniqueness

/-! Passage from identities of stationary Taylor series to simultaneous
identities on a real neighborhood. The family of tests may be infinite.
Only the domain of analyticity must be common to all the tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Set Filter Metric
open scoped Topology

variable {E H T I J ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype ι]

/-- The proposed identity holds coefficient by coefficient on every
analytic arc contained in the real zero set. -/
def Vanishes (h : E → H) (F : I → E → T) : Prop :=
  ∀ γ : ℝ → E, AnalyticAt ℝ γ 0 → γ 0 = 0 → (∀ᶠ t in 𝓝 0, h (γ t) = 0) →
    ∀ i, HasFPowerSeriesAt (F i ∘ γ) (0 : FormalMultilinearSeries ℝ ℝ T) 0

variable {h : E → H} {F : I → E → T}

theorem Vanishes.along [CompleteSpace E] (hv : Vanishes h F)
    (ha : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (F i) z)
    {π : (ι → ℝ) → E} {a : ι → ℝ} (hp : AnalyticAt ℝ π a) (hz : π a = 0) :
    Along h π a (fun z => ∀ i, F i z = 0) := by
  have ht : Tendsto π (𝓝 a) (𝓝 0) := hz ▸ hp.continuousAt.tendsto
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hp.eventually_analyticAt.and (ht.eventually ha))
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t htr
  intro v hv1 hs i
  let L := fun s : ℝ => a + s • v
  have hl (s : ℝ) : AnalyticAt ℝ L s :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hb : AnalyticOnNhd ℝ (F i ∘ π ∘ L) (ball 0 r) := by
    intro s hsr
    have hd : dist (L s) a < r := by
      rw [show L s = a + s • v from rfl, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv1).trans_lt (by simpa using hsr)
    obtain ⟨hπ, hi⟩ := hball hd
    exact ((hi i).comp hπ).comp (hl s)
  have hg := hv (π ∘ L) (hp.comp_of_eq (hl 0) (by simp [L]))
    (by simp [L, hz]) hs i
  exact hb.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℝ) r).isPreconnected (mem_ball_self hr) hg.eventually_eq_zero htr

theorem Cover.identity [Finite J] [NormedSpace ℝ H] [CompleteSpace E] (C : Cover J ι h)
    (hv : Vanishes h F) (ha : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (F i) z) :
    ∀ᶠ z in 𝓝 0, h z = 0 → ∀ i, F i z = 0 :=
  C.near_zero fun j a hm hz => hv.along ha (C.analytic j a hm) hz

namespace Detector

variable {A : Type*} [Fintype A] (X : Detector A E) (p : E → Table A)

/-- The finite letter columns provide the zero-set coordinate. -/
def defect (z : E) : E := X.eval (p z) - (X.eval (p 0) + z)

theorem analytic_defect
    (hp : ∀ a, AnalyticAt ℝ (fun z => p z X.sites a) 0) : AnalyticAt ℝ (X.defect p) 0 := by
  unfold defect eval
  refine AnalyticAt.fun_sub (Finset.analyticAt_fun_sum _ fun a _ => ?_)
    (analyticAt_const.fun_add analyticAt_id)
  exact (hp a).fun_smul analyticAt_const

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
