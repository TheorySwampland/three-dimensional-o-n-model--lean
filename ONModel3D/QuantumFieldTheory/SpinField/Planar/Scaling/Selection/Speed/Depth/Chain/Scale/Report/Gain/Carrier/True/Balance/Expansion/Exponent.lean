module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Reserve enough moments for a prescribed order of expansion. The
loss parameter is selected before any polynomial distance weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter Reference
open Real (exp log)
open scoped Classical Topology

variable {P : Precision} {s N n I k m a : ℕ} {x y e R d D c C T : ℝ}

open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (loss)

variable {κ M L : ℝ}

variable {B t j : ℕ}

def jetScale (B : ℕ) (x : ℝ) := exp (-(4*(B:ℝ)*x))

def jetReserve (B t : ℕ) := 3*B*(t+2)

def jetPrecision (B t : ℕ) (hx : 256 ≤ x) : Precision where
  H := exp x
  E := exp (-((jetReserve B t:ℝ)*x))
  reserve := jetReserve B t
  large := le_trans (by linarith only [hx]) (Real.add_one_le_exp x)
  positive := Real.exp_pos _
  small := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hx])))
  tail := by rw [← Real.exp_natCast_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem jetScale_small (B : ℕ) (hx : 256 ≤ x) : jetScale B x ≤ 1 := by
  have hx' : 0 ≤ x := by linarith only [hx]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem jetPrecision_cost (hx : 256 ≤ x) (hj : j ≤ B) :
    (jetPrecision B t hx).err j ≤ jetScale B x^(((t+1:ℕ):ℝ)/2) := by
  change exp x ^ j * exp (-((jetReserve B t:ℝ)*x)) ≤ exp (-(4*(B:ℝ)*x))^_
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_mul]
  have hx' : 0 ≤ x := by linarith only [hx]
  have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hx'
  unfold jetReserve
  push_cast
  apply Real.exp_le_exp.mpr
  linarith only [hu,mul_nonneg (Nat.cast_nonneg B) hx',
    mul_nonneg (Nat.cast_nonneg B) (mul_nonneg (Nat.cast_nonneg t) hx')]

theorem jetPrecision_small (hx : 256 ≤ x) (hB : 1 ≤ B) (t : ℕ) :
    (exp x * jetScale B x)^(t+2) ≤ (jetPrecision B t hx).E := by
  rw [jetScale,← Real.exp_add,← Real.exp_natCast_mul]
  change exp _ ≤ exp (-((jetReserve B t:ℝ)*x))
  rw [Real.exp_le_exp]
  unfold jetReserve
  push_cast
  have hx' : 0 ≤ x := by linarith only [hx]
  have hu := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ B by exact_mod_cast hB)
    (mul_nonneg (show 0 ≤ (t:ℝ)+2 by positivity) hx')
  linarith only [hu]

theorem jetPrecision_decay (hx : 256 ≤ x) (hs : R*x ≤ s) (hd : 0 < d)
    (hr : (jetReserve B t:ℝ)*j ≤ d*R) :
    exp (-(d*s)) ≤ (jetPrecision B t hx).E^j := by
  change exp _ ≤ exp (-((jetReserve B t:ℝ)*x))^j
  rw [← Real.exp_natCast_mul]
  have he := mul_le_mul_of_nonneg_right hr (show 0 ≤ x by linarith only [hx])
  exact Real.exp_le_exp.mpr (by linarith only [he,mul_le_mul_of_nonneg_left hs hd.le])

theorem jetPrecision_tail (hx : 256 ≤ x) (hs : R*x ≤ s) (hd : 0 < d)
    (hr : (jetReserve B t:ℝ) ≤ d*R) :
    exp (-(d*s)) ≤ (jetPrecision B t hx).E := by
  simpa only [pow_one] using jetPrecision_decay (j := 1) hx hs hd
    (by simpa using hr : (jetReserve B t:ℝ)*((1:ℕ):ℝ) ≤ d*R)

theorem jetPrecision_shift (hx : 256 ≤ x) (hs : R*x ≤ s) (hd : 0 < d)
    (hr : (jetReserve B t:ℝ) + 4*B*j ≤ d*R) :
    jetScale B x^(-(j:ℝ)) * exp (-(d*s)) ≤ (jetPrecision B t hx).E := by
  rw [jetScale,← Real.exp_mul,← Real.exp_add]
  have he := mul_le_mul_of_nonneg_right hr (show 0 ≤ x by linarith only [hx])
  exact Real.exp_le_exp.mpr (by linarith only [he,mul_le_mul_of_nonneg_left hs hd.le])

theorem jetPrecision_separate (hx : 256 ≤ x) (hs : R*x ≤ s) (hd : 0 < d)
    (hC : C ≤ exp x) (hr : (jetReserve B t:ℝ)*j + 1 ≤ d*R) :
    C*exp (-(d*s)) ≤ (jetPrecision B t hx).E^j := by
  refine le_trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) ?_
  change exp _ * exp _ ≤ exp (-((jetReserve B t:ℝ)*x))^j
  rw [← Real.exp_natCast_mul,← Real.exp_add]
  have he := mul_le_mul_of_nonneg_right hr (show 0 ≤ x by linarith only [hx])
  exact Real.exp_le_exp.mpr (by linarith only [he,mul_le_mul_of_nonneg_left hs hd.le])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
