module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Edge

/-! The count normalizes the pressure, and the terminal count can be
increased without changing any preceding graph, letter, derivative or
transfer. The terminal logarithm will be divided by this same count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance

open Reference Reference.Tuning Finset Translation.Vacuum
open scoped Classical

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {R C L : ℝ}

def Slice.pad (a : Slice V) (d : ℕ) : Slice V where
  layer := {a.layer with
    count := a.layer.count + d
    positive := Nat.add_pos_left a.layer.positive d}
  state := a.state
  flip := a.flip
  twice := a.twice
  commute := a.commute

variable {a : Slice V} {z : Slice W}

namespace Edge

variable (e : Edge a z R C L) (d : ℕ)

def atEnd : a.layer.Combine (z.pad d).layer R C L where
  scalar := e.step.scalar
  F := e.step.F
  π := e.step.π
  contract := e.step.contract
  proximity := e.step.proximity
  tracks := e.step.tracks
  J := e.step.J
  r := e.step.r
  P := e.step.P
  p := e.step.p
  K := e.step.K
  Y := e.step.Y
  site := e.step.site
  analytic := e.step.analytic
  B := e.step.B
  sizing := e.step.sizing
  priced := e.step.priced
  initial := e.step.initial
  smooth := e.step.smooth

def padded : Edge a (z.pad d) R C L where
  step := e.atEnd d
  symmetric := ⟨e.symmetric.vanish,e.symmetric.commute⟩
  raw := {
    E := e.raw.E
    v := e.raw.v
    unit := e.raw.unit
    zero := e.raw.zero
    analytic := e.raw.analytic
    register := e.raw.register
    reject := e.raw.reject }
  linear := e.linear
  carry := e.carry
  exchange := e.exchange
  decode := e.decode
  derivative := e.derivative
  balanced := e.balanced
  agree := e.agree

def shift {k : ℕ} (h : k = 0) : Edge (a.pad k) (z.pad d) R C L := by
  subst k
  exact e.padded d

theorem shift_derivative {k : ℕ} (h : k = 0) :
    (e.shift d h).step.derivative = e.step.derivative := by subst k; rfl

theorem shift_transfer {k : ℕ} (h : k = 0) :
    (e.shift d h).step.transfer = e.step.transfer := by subst k; rfl

theorem shift_pressure {k : ℕ} (h : k = 0) :
    (a.pad k).layer.pressure (e.shift d h).step.scalar.a = a.layer.pressure e.step.scalar.a := by
  subst k
  rfl

end Edge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance
end
