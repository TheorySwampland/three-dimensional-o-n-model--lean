module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Delta
import Mathlib.Analysis.Normed.Ring.Units

/-! A finite renewal operator together with the source term of an insertion and one external observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Filter Letter.Period Letter.Period.Magnetic Germ
open scoped Topology Ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "Z" => (ι → ℝ)
local notation "V" => (κ → ℝ)

/-- All entries depend on a chart parameter near zero. The two convolutions
start in degree one. The direct contribution to the observation also includes
the unshifted source. -/
structure Loop (ι κ : Type) [Fintype κ] where
  gram : (ι → ℝ) → (κ → ℝ) →L[ℝ] κ → ℝ
  memory : (ι → ℝ) → Line (κ → ℝ) →L[ℝ] Line (κ → ℝ)
  step : ℕ → (ι → ℝ) → (κ → ℝ) →L[ℝ] κ → ℝ
  source : (ι → ℝ) → Line (κ → ℝ)
  direct : (ι → ℝ) → Line ℝ
  output : (ι → ℝ) → Line (κ → ℝ) →L[ℝ] Line ℝ
  edge : ℕ → (ι → ℝ) → (κ → ℝ) →L[ℝ] ℝ

namespace Loop

variable (l : Loop ι κ)

def operator (z : Z) : Line V →L[ℝ] Line V :=
  Line.move 0 (l.gram z) - l.memory z

def feedback (z : Z) : Line V →L[ℝ] Line V := (l.operator z)⁻¹ʳ

def relay (z : Z) : Line V →L[ℝ] Line ℝ := (l.output z).comp (l.feedback z)

def solution (z : Z) : Line ℝ := l.direct z + l.relay z (l.source z)

/-- Analyticity of the series and invertibility at the base point. -/
structure Regular : Prop where
  gram : AnalyticAt ℝ l.gram 0
  memory : AnalyticAt ℝ l.memory 0
  step : ∀ j, AnalyticAt ℝ (l.step j) 0
  source : AnalyticAt ℝ l.source 0
  direct : AnalyticAt ℝ l.direct 0
  output : AnalyticAt ℝ l.output 0
  edge : ∀ j, AnalyticAt ℝ (l.edge j) 0
  unit : IsUnit (l.operator 0)
  past : ∀ᶠ z in 𝓝 0, Causal (l.memory z) (fun j => l.step j z)
  send : ∀ᶠ z in 𝓝 0, Causal (l.output z) (fun j => l.edge j z)

namespace Regular

variable {l} (h : l.Regular)
include h

theorem operator : AnalyticAt ℝ l.operator 0 :=
  (((Line.move (E := V) (F := V) 0).analyticAt _).comp h.gram).sub h.memory

theorem units : ∀ᶠ z in 𝓝 0, IsUnit (l.operator z) :=
  h.operator.continuousAt.eventually (Units.isOpen.mem_nhds h.unit)

theorem feedback : AnalyticAt ℝ l.feedback 0 := by
  obtain ⟨v,hv⟩ := h.unit
  have hi : AnalyticAt ℝ Ring.inverse (l.operator 0) := hv ▸ analyticAt_inverse v
  exact hi.comp h.operator

theorem relay : AnalyticAt ℝ l.relay 0 :=
  ((ContinuousLinearMap.compL ℝ (Line V) (Line V) (Line ℝ)).analyticAt_bilinear _).comp
    (h.output.prod h.feedback)

theorem solution : AnalyticAt ℝ l.solution 0 :=
  h.direct.add (analytic_apply h.relay h.source)

end Regular

variable {l} {z : (ι → ℝ)}

omit [Fintype ι]

theorem shift (hp : Causal (l.memory z) (fun j => l.step j z)) (x : Line V) :
    l.operator z (Line.move (-1) 1 x) = Line.move (-1) 1 (l.operator z x) := by
  rw [operator,_root_.sub_apply,_root_.sub_apply,hp.shift,map_sub]
  refine congrArg (· - _) ?_
  apply BoundedContinuousFunction.ext
  intro n
  simp only [Line.move_apply,sub_zero]
  rfl

theorem relay_operator (hu : IsUnit (l.operator z)) (x : Line V) :
    l.relay z (l.operator z x) = l.output z x := by
  have h : l.feedback z (l.operator z x) = x :=
    congrArg (fun T : Line V →L[ℝ] Line V => T x) (Ring.inverse_mul_cancel _ hu)
  rw [relay,ContinuousLinearMap.comp_apply,h]

theorem relay_delta (hu : IsUnit (l.operator z))
    (hp : Causal (l.memory z) (fun j => l.step j z))
    (hs : Causal (l.output z) (fun j => l.edge j z)) (a : ℝ) (x : Line V) :
    l.relay z (delta a x) = delta a (l.relay z x) := by
  have h : l.operator z (l.feedback z x) = x :=
    congrArg (fun T : Line V →L[ℝ] Line V => T x) (Ring.mul_inverse_cancel _ hu)
  conv_lhs => rw [← h,← delta_map (shift hp),relay_operator hu]
  exact delta_map hs.shift a _

end Loop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
