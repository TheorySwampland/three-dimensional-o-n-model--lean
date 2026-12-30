module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A local display along one true circle. The containing frame
need only contain the prescribed spherical neighborhood. Both the
reading and the frame may vary arbitrarily with the curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set Biarc
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {M : Set ℂ → VonNeumannAlgebra H} {F X Y : Set ℂ}
    {a l w c d : ℝ} {f : Frame}

def arc (f : Frame) (a : ℝ) : Set ℂ := {z | 0 < f.score a (stereo z)}

theorem continuous_score (f : Frame) (a : ℝ) : Continuous fun z => f.score a (stereo z) :=
  continuous_const.sub (continuous_const.inner stereo_continuous)

theorem arc_open (f : Frame) (a : ℝ) : IsOpen (arc f a) :=
  isOpen_lt continuous_const (continuous_score f a)

structure Display (f : Frame) (a l w : ℝ) (F Y : Set ℂ) : Prop where
  anchor : -(3/4 : ℝ) ≤ f.base 0
  frame : IsOpen F
  room : f.disk l ⊆ F
  opened : IsOpen Y
  localizes : Y ⊆ f.disk (l/1000000)
  edge : ∀ z ∈ Y, f.score a (stereo z) ∈ Icc (-w) 0

def Paid (x : H) (M : Set ℂ → VonNeumannAlgebra H) (l w a c : ℝ) : Prop :=
  ∀ (f : Frame) (F Y : Set ℂ), Display f a l w F Y →
    frameCharge x M (arc f a) F Y ≤ ENNReal.ofReal c

theorem Paid.mono (h : Paid x M l w a c) (hc : c ≤ d) : Paid x M l w a d :=
  fun f F Y hd => (h f F Y hd).trans (ENNReal.ofReal_le_ofReal hc)

theorem Paid.apply (h : Paid x M l w a c) (hd : Display f a l w F Y)
    (hx : X ∩ F = arc f a ∩ F) : frameCharge x M X F Y ≤ ENNReal.ofReal c := by
  rw [frameCharge,hx]
  exact h f F Y hd

namespace Display

theorem disjoint (h : Display f a l w F Y) : Disjoint (arc f a) Y :=
  Set.disjoint_left.mpr fun z hz hy => (show 0 < f.score a (stereo z) from hz).not_ge (h.edge z hy).2

theorem within (h : Display f a l w F Y) (hl : 0 < l) : Y ⊆ F :=
  h.localizes.trans ((show f.disk (l/1000000) ⊆ f.disk l from
    fun z hz => lt_of_lt_of_le (show ‖stereo z - f.base‖ < l/1000000 from hz)
      (by linarith only [hl])).trans h.room)

theorem widen (h : Display f a l w F Y) (hw : w ≤ d) : Display f a l d F Y :=
  ⟨h.anchor,h.frame,h.room,h.opened,h.localizes,
    fun z hz => Icc_subset_Icc (neg_le_neg hw) le_rfl (h.edge z hz)⟩

end Display

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
