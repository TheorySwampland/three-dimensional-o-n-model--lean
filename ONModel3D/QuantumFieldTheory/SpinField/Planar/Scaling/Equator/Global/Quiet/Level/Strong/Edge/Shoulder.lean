module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A pair of circular shoulders for a local reading. The circles
can be different on the two sides. No description of the central
part of the condition is needed beyond its height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Metric Set Real
open scoped ComplexConjugate

def coord (c : ℂ) (u : Circle) (z : ℂ) : ℂ := conj (u:ℂ) * (z-c)

def locate (c : ℂ) (u : Circle) (z : ℂ) : ℂ := c + (u:ℂ) * z

def band (c : ℂ) (u : Circle) (s e : ℝ) :=
  {z : ℂ | e*(coord c u z).re ∈ Ioo (12*s) (18*s) ∧ |(coord c u z).im| ≤ 3*s}

def side (c : ℂ) (u : Circle) (s e : ℝ) (o : ℂ) (r w : ℝ) : Prop :=
  (∀ z ∈ band c u s e, (coord c u z).im = -w → dist z o ≤ r) ∧
  (∀ z ∈ band c u s e, (coord c u z).im = w → r ≤ dist z o)

structure Shoulder (N : Set ℂ) (c : ℂ) (u : Circle) (s e : ℝ) where
  center : ℂ
  radius : ℝ
  large : s ≤ radius
  round : N ∩ band c u s e = ball center radius ∩ band c u s e ∨
    N ∩ band c u s e = (closedBall center radius)ᶜ ∩ band c u s e
  across : side c u s e center radius (2*s) ∨ side c u s e center radius (-(2*s))
  slope : ∀ z ∈ band c u s e, dist z center = radius →
    ∀ w ∈ band c u s e, dist w center = radius →
      |(coord c u z).im - (coord c u w).im| ≤ |(coord c u z).re - (coord c u w).re|

structure Sides (N : Set ℂ) (c : ℂ) (u : Circle) (s : ℝ) : Prop where
  pos : 0 < s
  opened : IsOpen N
  flat : ∀ z ∈ frontier N, dist z c < 18*s → |(coord c u z).im| ≤ s
  shoulders : ∀ e : ℝ, |e| = 1 → Nonempty (Shoulder N c u s e)

variable {c z w : ℂ} {u : Circle} {s e : ℝ}

theorem coord_locate (c : ℂ) (u : Circle) (z : ℂ) : coord c u (locate c u z) = z := by
  rw [coord,locate,add_sub_cancel_left,← mul_assoc,← Circle.coe_inv_eq_conj,
    ← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_mul]

theorem locate_continuous (c : ℂ) (u : Circle) : Continuous (locate c u) :=
  continuous_const.add (continuous_const.mul continuous_id)

theorem norm_coord (c : ℂ) (u : Circle) (z : ℂ) : ‖coord c u z‖ = dist z c := by
  rw [coord,norm_mul,Complex.norm_conj,Circle.norm_coe,one_mul,dist_eq_norm]

theorem dist_locate (c : ℂ) (u : Circle) (z : ℂ) : dist (locate c u z) c = ‖z‖ := by
  rw [← norm_coord c u,coord_locate]

theorem dist_coord (c : ℂ) (u : Circle) (z w : ℂ) :
    ‖coord c u z - coord c u w‖ = dist z w := by
  rw [coord,coord,← mul_sub,sub_sub_sub_cancel_right,norm_mul,Complex.norm_conj,
    Circle.norm_coe,one_mul,dist_eq_norm]

theorem coord_sq (c : ℂ) (u : Circle) (z : ℂ) :
    (coord c u z).re ^ 2 + (coord c u z).im ^ 2 = dist z c ^ 2 := by
  rw [← norm_coord c u,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]

theorem horizontal (c : ℂ) (u : Circle) (z w : ℂ) :
    |(coord c u z).re-(coord c u w).re| ≤ dist z w := by
  rw [← Complex.sub_re,← dist_coord c u]
  exact Complex.abs_re_le_norm _

theorem vertical (c : ℂ) (u : Circle) (z w : ℂ) :
    |(coord c u z).im-(coord c u w).im| ≤ dist z w := by
  rw [← Complex.sub_im,← dist_coord c u]
  exact Complex.abs_im_le_norm _

theorem dist_le (c : ℂ) (u : Circle) (z w : ℂ) :
    dist z w ≤ |(coord c u z).re-(coord c u w).re| + |(coord c u z).im-(coord c u w).im| := by
  rw [← Complex.sub_re,← Complex.sub_im,← dist_coord c u]
  exact Complex.norm_le_abs_re_add_abs_im _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
end
