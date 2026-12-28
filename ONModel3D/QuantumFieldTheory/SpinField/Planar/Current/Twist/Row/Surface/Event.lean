module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Level
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Definition
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The height recorded at the end of a segment and the gradient
recorded at its start. The event is measurable also for the rounded
shell, whose differential may vanish away from the selected cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open NonGaussian Budget Height Height.Wave
open Height.Experiment (past past_eq)

def value (F : Space → ℝ) (δ : ℝ) (k₀ k : ℕ) (l : List Segment)
    (s : Segment) (ω : ℕ → Coeff) :=
  level F ω δ k₀ k (past l s ++ [s])

def slope (F : Space → ℝ) (δ : ℝ) (k₀ k : ℕ) (l : List Segment)
    (s : Segment) (ω : ℕ → Coeff) (x : Space) :=
  ‖fderiv ℝ (level F ω δ k₀ k (past l s)) x‖

def events {I : Type} (F : Space → ℝ) (loc : I → Site) (K A δ : ℝ)
    (k₀ k : ℕ) (l : List Segment) : Event I (ℕ → Coeff) :=
  test loc K A (value F δ k₀ k l) (slope F δ k₀ k l)

variable {F : Space → ℝ} {a : ℝ} {N : ℕ}

theorem continuous_level (hF : Continuous F) (δ : ℝ) (k₀ k : ℕ) (l : List Segment) :
    Continuous fun p : (ℕ → Coeff) × Space => level F p.1 δ k₀ k l p.2 :=
  hF.comp (continuous_compose δ k₀ k l)

theorem measurable_events_of_continuous {I : Type} (hF : Continuous F)
    (loc : I → Site) (K A δ : ℝ) (k₀ k : ℕ) (l : List Segment) (s : Segment)
    (x : I) (w : List I) : MeasurableSet (events F loc K A δ k₀ k l s x w) := by
  have : OpensMeasurableSpace Coeff := inferInstance
  have : SecondCountableTopology Coeff := inferInstance
  have : OpensMeasurableSpace (ℕ → Coeff) := Pi.opensMeasurableSpace
  refine measurableSet_test (F := value F δ k₀ k l) (G := slope F δ k₀ k l) ?_ ?_ x w
  · intro z
    exact ((continuous_level hF δ k₀ k (past l s ++ [s])).comp
      (continuous_id.prodMk (continuous_const (y := z)))).measurable
  · intro z
    have h := measurable_fderiv_with_param ℝ
      (f := fun ω => level F ω δ k₀ k (past l s)) (continuous_level hF δ k₀ k (past l s))
    exact (h.comp (measurable_id.prodMk (show Measurable (fun _ : ℕ → Coeff => z) from measurable_const))).norm

theorem measurable_events {I : Type} (hF : Variation F N a)
    (loc : I → Site) (K A δ : ℝ) (k₀ k : ℕ) (l : List Segment) (s : Segment)
    (x : I) (w : List I) : MeasurableSet (events F loc K A δ k₀ k l s x w) :=
  measurable_events_of_continuous hF.diff.continuous loc K A δ k₀ k l s x w

theorem positive_slope {X : ℕ → ℝ} {δ η : ℝ} {k₀ k J : ℕ} {s : Segment}
    {L M : List Segment} (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk₀ : 0 < k₀) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) (x : Space) :
    0 < slope F δ k₀ k (L ++ s::M) s ω x := by
  rw [slope,past_eq hL hk₀ hk]
  exact (before hL hF hk₀ hk hδ (by linarith only [hsm]) ω).pos x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
