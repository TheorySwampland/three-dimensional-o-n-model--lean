module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Stationary

/-! A bound on the one-input terms suffices. The nonlinear
expansion is only differentiated at the reference point and
may have a block-dependent radius and quadratic constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology


open ContinuousLinearMap (fst snd inl)
variable {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C b D γ : ℝ} {M : ℕ}

namespace Multi

variable {start : ℝ → U → E × V} {advance : ℝ → E × V → E × V}
    {J : U →L[ℝ] E} {S : E →L[ℝ] E} {h : Data E U}

def linear (S : E →L[ℝ] E) (R : V →L[ℝ] E × V) : E × V →L[ℝ] E × V :=
  (inl ℝ E V).comp (S.comp (fst ℝ E V)) + R.comp (snd ℝ E V)

structure Law (J : U →L[ℝ] E) (S : E →L[ℝ] E) (b γ : ℝ)
    (start : ℝ → U → E × V) (advance : ℝ → E × V → E × V) : Prop where
  initial : HasStrictFDerivAt (Function.uncurry start) (fderiv ℝ (Function.uncurry start) 0) 0
  layer : HasStrictFDerivAt (Function.uncurry advance) (fderiv ℝ (Function.uncurry advance) 0) 0
  base : start 0 0 = 0
  zero : ∀ᶠ t in 𝓝 (0:ℝ), advance t 0 = 0
  first : ∃ c : ℝ, ∀ᶠ x in 𝓝 (0:U), ‖start 0 x - (J x,0)‖ ≤ c*‖x‖*‖x‖
  step : ∃ R : V →L[ℝ] E × V, ‖R‖ ≤ b^(3-γ) ∧
    ∃ c : ℝ, ∀ᶠ x in 𝓝 (0:E × V), ‖advance 0 x - linear S R x‖ ≤ c*‖x‖*‖x‖

theorem Law.input (a : Law J S b γ start advance) (hh : h.Bounds C b D γ)
    (hC : 1 ≤ C) (hb : 0 < b) (hj : h.J = J) (hs : ∀ i, h.A i = S) :
    ∃ R : V →L[ℝ] E × V, ∃ L, Input (C+1) b D γ L
      (fun _ => h.adjoin (fun _ => R)) start (fun t _ => advance t) := by
  obtain ⟨c,hc⟩ := a.first
  obtain ⟨R,hr,d,hd⟩ := a.step
  have hi := Menu.partial_eq (G := (inl ℝ E V).comp J) a.initial a.base hc
  have ha := Menu.partial_eq a.layer a.zero.self_of_nhds hd
  refine ⟨R,stationary (hh.adjoin hC hb (T := fun _ => R) (fun _ => hr))
    a.initial a.layer ?_ ?_ a.base a.zero⟩
  · rw [← hj] at hi
    exact hi
  intro i x
  rw [ha,Data.adjoin_apply,hs]
  rfl

end Multi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
