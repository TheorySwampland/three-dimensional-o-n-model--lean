module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Calibration

/-! Transfer reflection positivity to the stationary source law. A
finite list of windows only has to be visible from some depth on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]
    {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)}
    {M : SpinTest 2 → ℝ} {G : Source} {μ : FieldLaw 2}

/-- A bound is needed only on the tail of the auxiliary experiments.
Any magnetic probability realizing the specified germ is their weak limit. -/
theorem Approaches.tendsto {u : ℕ → FieldLaw 2} {B : ℝ}
    (h : Approaches u G) (hp : Continuous p) (hb : ∀ᶠ n in atTop, Bounded p B (u n))
    (hg : Generates G μ) : Tendsto u atTop (𝓝 μ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  obtain ⟨ν, hν, hl⟩ := (h.comp (tendsto_add_atTop_nat N)).realize hp
    (fun n => hN _ (Nat.le_add_left N n))
  exact (tendsto_add_atTop_iff_nat N).mp (hν.unique hg ▸ hl.1)

theorem Tilt.Calibration.tendsto (L : Tilt.Calibration T p M) (hg : Generates (line M) μ) :
    Tendsto (fun n => (T n).law) atTop (𝓝 μ) :=
  (L.small.approaches L.ratio_limit).tendsto L.continuous
    (L.small.bounded (mul_nonneg L.nonneg (Real.exp_pos _).le) L.ratio_bound) hg

namespace Reflection

variable {I : Type*} {u v : I → SpinTest 2}

/-- Weak convergence suffices. Thus the positivity test can use a
different, more local version of the first response. -/
theorem positive_of_limit (R : ∀ n, Split (T n))
    (ht : Tendsto (fun n => (T n).law) atTop (𝓝 μ))
    (hv : ∀ i, ∀ᶠ n in atTop, (R n).Visible (u i) (v i)) :
    Positive μ u v := by
  apply FinitePositive.extend
  intro s F
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht (form u v s F)
  refine closed_positive.mem_of_tendsto h ?_
  filter_upwards [(eventually_all_finset s).mpr (fun i _ => hv i)] with n hn
  exact (R n).at_depth s F hn

end Reflection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
