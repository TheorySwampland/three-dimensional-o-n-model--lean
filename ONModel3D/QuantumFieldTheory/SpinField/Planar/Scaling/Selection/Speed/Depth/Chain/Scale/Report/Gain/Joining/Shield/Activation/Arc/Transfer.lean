module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Divide

/-! Compare normal tests from different spatial domains at their common physical germ. Every coefficient then agrees before summing or stripping powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {B t : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {T : Wide → ℝ → Table.Map W}

variable {κ' W' : Type} [MeasurableSpace W'] {F' : Frame κ'}
    {η' θ' a' : Wide} {B' t' : ℝ} {X' : Finset Site} {D' : Record F' W' η' θ' B' X'}
    {T' : Wide → ℝ → Table.Map W'} {R : Reading W} {R' : Reading W'}
    (h : Motion D T t) (hr : D.Velocity R)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (he : R a 0 = T a t)
    (h' : Motion D' T' t') (hr' : D'.Velocity R')
    (ha' : η'.val ≤ a'.val) (hb' : a'.val ≤ θ'.val) (he' : R' a' 0 = T' a' t')

include h hr ha hb he h' hr' ha' hb' he'

theorem Motion.compare {x : N W} {y : N W'}
    (hx : ∀ᶠ z : ℝ in 𝓝 0,
      N.eval W x (T a (t+z)) = N.eval W' y (T' a' (t'+z))) (i : ℕ) :
    N.eval W x (R a i) = N.eval W' y (R' a' i) := by
  have h₁ := (expands (h.analytic a ha hb)).map (N.eval W x)
  have h₂ := (expands (h'.analytic a' ha' hb')).map (N.eval W' y)
  rw [h.identify hr ha hb he,h'.identify hr' ha' hb' he']
  exact congrFun (h₁.unique h₂ hx) i

theorem Motion.transfer {x : ℕ → N W} {y : ℕ → N W'}
    (hx : ∀ j, ∀ᶠ z : ℝ in 𝓝 0,
      N.eval W (x j) (T a (t+z)) = N.eval W' (y j) (T' a' (t'+z))) (m : ℕ) (s : ℂ) :
    divided R a x m s = divided R' a' y m s := by
  refine tsum_congr fun j => congrArg (· * s^j) (tsum_congr fun i => ?_)
  rw [h.compare hr ha hb he h' hr' ha' hb' he' (hx (m+j)) i]

theorem Motion.center {w : W} {w' : W'}
    (hx : ∀ᶠ z : ℝ in 𝓝 0,
      Real.exp a.val * T a (t+z) w = Real.exp a'.val * T' a' (t'+z) w') (s : ℝ) :
    series R a (Record.vacuum a w) s = series R' a' (Record.vacuum a' w') s := by
  have hh := (h.vacuum hr ha hb he w).unique (h'.vacuum hr' ha' hb' he' w') hx
  exact tsum_congr fun i => congrArg (· * s^i) (congrFun hh i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
