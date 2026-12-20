module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior
public import ONModel3D.StatisticalMechanics.Specification

/-! Single-site readings, their means and the signed gradient tests in
os/vector/surface.md, lines 107–120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram XY.Current

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {Q : Spin N → ℝ} {C : ℝ}

def atSite (hQ : Continuous Q) (x : Site) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => Q (σ x), hQ.comp (continuous_apply x)⟩

def mean (μ : ProbabilityMeasure (SpinConfiguration N)) (Q : Spin N → ℝ) (x : Site) : ℝ :=
  ∫ σ, Q (σ x) ∂μ.toMeasure

def difference (Q : Spin N → ℝ) (E : Finset LatticeBond) (w : LatticeBond → ℝ)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ e ∈ E, w e * (Q (σ e.1) - Q (σ (target e)))

def energy (B : Finset Site) (m : Site → ℝ) : ℝ :=
  ∑ e ∈ internalBonds B, (m e.1 - m (target e))^2

def GradientBound (μ : ProbabilityMeasure (SpinConfiguration N)) (Q : Spin N → ℝ)
    (C : ℝ) : Prop :=
  ∀ (E : Finset LatticeBond) (w : LatticeBond → ℝ),
    (∫ σ, Real.exp (difference Q E w σ) ∂μ.toMeasure) ≤
      Real.exp (C * (∑ e ∈ E, (w e)^2) / 2)

theorem continuous_difference (hQ : Continuous Q) (E : Finset LatticeBond)
    (w : LatticeBond → ℝ) : Continuous (difference Q E w) :=
  continuous_finsetSum E fun e _ => continuous_const.mul
    ((atSite hQ e.1).continuous.sub (atSite hQ (target e)).continuous)

theorem depends_difference (Q : Spin N → ℝ) (B : Finset Site) (w : LatticeBond → ℝ) :
    DependsOn (difference Q (internalBonds B) w) (B : Set Site) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h _ (mem_internal.mp he).1,h _ (mem_internal.mp he).2]

theorem integral_difference (hQ : Continuous Q) (μ : ProbabilityMeasure (SpinConfiguration N))
    (E : Finset LatticeBond) (w : LatticeBond → ℝ) :
    (∫ σ, difference Q E w σ ∂μ.toMeasure) =
      ∑ e ∈ E, w e * (mean μ Q e.1 - mean μ Q (target e)) := by
  have hi (x : Site) : Integrable (fun σ => Q (σ x)) μ.toMeasure :=
    (atSite hQ x).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold difference
  refine (integral_finsetSum E (fun e _ =>
    ((hi e.1).sub (hi (target e))).const_mul (w e))).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_const_mul]
  exact congrArg (w e * ·) (integral_sub (hi e.1) (hi (target e)))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
