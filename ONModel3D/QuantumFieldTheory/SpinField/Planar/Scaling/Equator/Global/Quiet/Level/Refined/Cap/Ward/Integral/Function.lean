module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Integral.Flux
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Real test functions on the disk carry their two directional
derivatives, continuous up to the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral

open MeasureTheory Metric Real Set
open scoped Topology

variable {D : ℝ} {F G : ℂ → ℝ}

structure Test (D : ℝ) where
  val : ℂ → ℝ
  dx : ℂ → ℝ
  dy : ℂ → ℝ
  cont : ContinuousOn val (closedBall 0 D)
  cont_x : ContinuousOn dx (closedBall 0 D)
  cont_y : ContinuousOn dy (closedBall 0 D)
  slope_x : Slope D val dx 1
  slope_y : Slope D val dy Complex.I

namespace Test

def constant (c : ℝ) : Test D where
  val _ := c
  dx _ := 0
  dy _ := 0
  cont := continuousOn_const
  cont_x := continuousOn_const
  cont_y := continuousOn_const
  slope_x _ _ := hasDerivAt_const _ _
  slope_y _ _ := hasDerivAt_const _ _

def x (D : ℝ) : Test D where
  val z := z.re
  dx _ := 1
  dy _ := 0
  cont := Complex.continuous_re.continuousOn
  cont_x := continuousOn_const
  cont_y := continuousOn_const
  slope_x z _ := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_add z.re
  slope_y z _ := by simpa using hasDerivAt_const (0:ℝ) z.re

def y (D : ℝ) : Test D where
  val z := z.im
  dx _ := 0
  dy _ := 1
  cont := Complex.continuous_im.continuousOn
  cont_x := continuousOn_const
  cont_y := continuousOn_const
  slope_x z _ := by simpa using hasDerivAt_const (0:ℝ) z.im
  slope_y z _ := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_add z.im

def add (a b : Test D) : Test D where
  val z := a.val z + b.val z
  dx z := a.dx z + b.dx z
  dy z := a.dy z + b.dy z
  cont := a.cont.add b.cont
  cont_x := a.cont_x.add b.cont_x
  cont_y := a.cont_y.add b.cont_y
  slope_x z hz := (a.slope_x z hz).fun_add (b.slope_x z hz)
  slope_y z hz := (a.slope_y z hz).fun_add (b.slope_y z hz)

def sub (a b : Test D) : Test D where
  val z := a.val z - b.val z
  dx z := a.dx z - b.dx z
  dy z := a.dy z - b.dy z
  cont := a.cont.sub b.cont
  cont_x := a.cont_x.sub b.cont_x
  cont_y := a.cont_y.sub b.cont_y
  slope_x z hz := (a.slope_x z hz).fun_sub (b.slope_x z hz)
  slope_y z hz := (a.slope_y z hz).fun_sub (b.slope_y z hz)

theorem product (a b p q : ℂ → ℝ) (e : ℂ) (hp : Slope D a p e)
    (hq : Slope D b q e) : Slope D (fun z => a z * b z) (fun z => p z * b z + a z * q z) e := by
  intro z hz
  have h := (hp z hz).mul (hq z hz)
  rw [zero_smul,add_zero] at h
  exact h

def mul (a b : Test D) : Test D where
  val z := a.val z * b.val z
  dx z := a.dx z * b.val z + a.val z * b.dx z
  dy z := a.dy z * b.val z + a.val z * b.dy z
  cont := a.cont.mul b.cont
  cont_x := (a.cont_x.mul b.cont).add (a.cont.mul b.cont_x)
  cont_y := (a.cont_y.mul b.cont).add (a.cont.mul b.cont_y)
  slope_x := product _ _ _ _ _ a.slope_x b.slope_x
  slope_y := product _ _ _ _ _ a.slope_y b.slope_y

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral
end
