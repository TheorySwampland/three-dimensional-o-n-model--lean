module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Normalize

/-! Both recurrences have the same invertible operator at the reference table. The negative recurrence keeps its one-step matrix on the left. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024


variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}


local notation "Op" => G →L[ℝ] G
local notation "Col" => Flow.Column X G
local notation "Line" => Flow.Seq (Flow.Column X G)


def upper (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : ℝ) (M : Op) : Flow.Seq (Flow.Column X G) →L[ℝ] Flow.Seq (Flow.Column X G) :=
  1 - (push θ).comp (act X M)

def lower (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : ℝ) (M : Op) : Flow.Seq (Flow.Column X G) →L[ℝ] Flow.Seq (Flow.Column X G) :=
  act X M - push θ

def forward (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : ℝ) (M : Op) : (Flow.Column X G) →L[ℝ] Flow.Seq (Flow.Column X G) :=
  (_root_.Ring.inverse (upper X θ M)).comp Fold.inject

def backward (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : ℝ) (M : Op) : (Flow.Column X G) →L[ℝ] Flow.Seq (Flow.Column X G) :=
  (_root_.Ring.inverse (lower X θ M)).comp ((act X M).comp Fold.inject)

theorem upper_analytic (θ : ℝ) :
    AnalyticAt ℝ (upper X θ) (1 : Op) :=
  analyticAt_const.sub (Chart.analytic_comp analyticAt_const ((act (G := G) X).analyticAt (𝕜 := ℝ) (1 : Op)))

theorem lower_analytic (θ : ℝ) :
    AnalyticAt ℝ (lower X θ) (1 : Op) :=
  ((act (G := G) X).analyticAt (𝕜 := ℝ) (1 : Op)).sub analyticAt_const

variable [CompleteSpace G]

theorem upper_unit (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    IsUnit (upper X θ (1 : Op)) := by
  rw [upper,act_one]
  exact isUnit_one_sub_of_norm_lt_one (push_norm h)

theorem lower_unit (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    IsUnit (lower X θ (1 : Op)) := by
  rw [lower,act_one]
  exact isUnit_one_sub_of_norm_lt_one (push_norm h)

theorem valid (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ M : Op in 𝓝 1, IsUnit M ∧ IsUnit (upper X θ M) ∧ IsUnit (lower X θ M) :=
  Eventually.and (Units.isOpen.mem_nhds isUnit_one)
    ((((upper_analytic (X := X) (G := G) θ).continuousAt.tendsto).eventually
      (Units.isOpen.mem_nhds (upper_unit h))).and
    (((lower_analytic (X := X) (G := G) θ).continuousAt.tendsto).eventually
      (Units.isOpen.mem_nhds (lower_unit h))))

theorem forward_analytic (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (forward X θ) (1 : Op) := by
  obtain ⟨u,hu⟩ := upper_unit (X := X) (G := G) h
  have hi : AnalyticAt ℝ _root_.Ring.inverse (upper X θ (1 : Op)) := hu ▸ analyticAt_inverse u
  exact Chart.analytic_comp (hi.comp (upper_analytic θ)) analyticAt_const

theorem backward_analytic (h : θ ∈ Set.Ioo (0:ℝ) 1) :
    AnalyticAt ℝ (backward X θ) (1 : Op) := by
  obtain ⟨u,hu⟩ := lower_unit (X := X) (G := G) h
  have hi : AnalyticAt ℝ _root_.Ring.inverse (lower X θ (1 : Op)) := hu ▸ analyticAt_inverse u
  exact Chart.analytic_comp (hi.comp (lower_analytic θ))
    (Chart.analytic_comp ((act (G := G) X).analyticAt (𝕜 := ℝ) (1 : Op)) analyticAt_const)

omit [CompleteSpace G] in
theorem upper_forward {M : Op} (hu : IsUnit (upper X θ M)) :
    (upper X θ M).comp (forward X θ M) = Fold.inject := by
  rw [forward,← ContinuousLinearMap.comp_assoc]
  change (upper X θ M * _root_.Ring.inverse (upper X θ M)).comp Fold.inject = _
  rw [_root_.Ring.mul_inverse_cancel _ hu]
  rfl

omit [CompleteSpace G] in
theorem lower_backward {M : Op} (hu : IsUnit (lower X θ M)) :
    (lower X θ M).comp (backward X θ M) = (act X M).comp Fold.inject := by
  rw [backward,← ContinuousLinearMap.comp_assoc]
  change (lower X θ M * _root_.Ring.inverse (lower X θ M)).comp _ = _
  rw [_root_.Ring.mul_inverse_cancel _ hu]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
