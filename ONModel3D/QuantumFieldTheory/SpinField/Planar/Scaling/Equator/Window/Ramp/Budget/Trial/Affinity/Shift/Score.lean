module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Score
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The Hellinger supporting line evaluated at the actual even
channel. Every such score is a function of the two local records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Exterior (read continuous_read)
open LayerBridge.Surface
open Relay Relay.Angle

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D V : Finset Site} {β : ℝ}

def slope (d : ℝ) := 1 - 1 / Real.sqrt d

def intercept (d : ℝ) := 1 - Real.sqrt d

theorem tangent {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    t * slope d + intercept d ≤ (Real.sqrt t - 1)^2 := by
  have hx := Real.sqrt_pos.mpr hd
  unfold slope intercept
  field_simp
  nlinarith only [sq_nonneg (Real.sqrt t - Real.sqrt d),
    congrArg (· * Real.sqrt d) (Real.sq_sqrt ht), Real.sq_sqrt ht]

theorem tangent_eq {d : ℝ} (hd : 0 < d) :
    slope d * d + intercept d = (Real.sqrt d - 1)^2 := by
  have hx := Real.sqrt_pos.mpr hd
  unfold slope intercept
  field_simp
  nlinarith only [congrArg (· * Real.sqrt d) (Real.sq_sqrt hd.le),Real.sq_sqrt hd.le]

theorem twice (σ : SpinConfiguration 2) : turn (-1) (turn (-1) σ) = σ := by
  funext x
  simp [turn]

def score (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (φ : ℝ → ℝ) : Pair := fun σ τ => φ (signAverage β μ D C τ (read C σ))

theorem right (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (φ : ℝ → ℝ) (σ τ : SpinConfiguration 2) :
    score β μ D C φ σ (turn (-1) τ) = score β μ D C φ σ τ := by
  rw [score,score,signAverage,signAverage,twice,add_comm]

theorem left (hi : Invariant β μ C) (D : Finset Site) (φ : ℝ → ℝ)
    (σ τ : SpinConfiguration 2) :
    score β μ D C φ (turn (-1) σ) τ = score β μ D C φ σ τ := by
  have he (η : SpinConfiguration 2) : channel β μ D C (turn (-1) η) (read C (turn (-1) σ)) =
      channel β μ D C η (read C σ) := by
    rw [turn_rotate,turn_rotate]
    exact hi.channel_rotate D (XY.spinMul (-1)) η (read C σ)
  have he' := he (turn (-1) τ)
  rw [twice] at he'
  rw [score,score,signAverage,signAverage,he,he',add_comm]

theorem test (hi : Invariant β μ C) (hc : C ⊆ D) (hd : neighborhood D \ D ⊆ V)
    {φ : ℝ → ℝ} (hf : ContinuousOn φ (Set.Ioi 0)) : Test C V (score β μ D C φ) := by
  refine ⟨?_,?_,?_,left hi D φ,right β μ D C φ⟩
  · let g (u : SpinConfiguration 2 × SpinConfiguration 2) := (u.2, read C u.1)
    have hg : Continuous g := continuous_snd.prodMk
      ((continuous_read (N := 2) C).comp continuous_fst)
    have h : Continuous ((signAverage β μ D C).uncurry ∘ g) :=
      (joint_signAverage β μ D C).comp hg
    exact hf.comp_continuous h fun u => signAverage_pos β μ D C u.2 (read C u.1)
  · intro τ σ σ' he
    have hr : read C σ = read C σ' := funext fun i => he i i.property
    simp only [score,hr]
  intro σ τ τ' he
  exact congrArg φ (congrFun (Distance.sign_boundary β μ hc
    (σ := τ) (τ := τ') (fun i h => he i (hd h))) _)

theorem slope_continuous : ContinuousOn slope (Set.Ioi 0) :=
  continuousOn_const.sub (continuousOn_const.div continuous_id.continuousOn.sqrt
    (fun _ h => (Real.sqrt_pos.mpr h).ne'))

theorem intercept_continuous : ContinuousOn intercept (Set.Ioi 0) :=
  continuousOn_const.sub continuous_id.continuousOn.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift
end
