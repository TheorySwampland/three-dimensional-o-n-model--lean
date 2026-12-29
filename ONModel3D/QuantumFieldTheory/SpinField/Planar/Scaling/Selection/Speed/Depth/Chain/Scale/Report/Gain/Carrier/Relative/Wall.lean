module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A second moment of the changed shell needs only the separate
high moments of the two shell functions in their own laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Finset Filter MeasureTheory NonGaussian Reference
open Meet.Reading (project positive record)
open Meet.Taylor (table loss direction)
open Real (log exp)
open Interior (sharp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k m n a J : ℕ} {d D δ κ : ℝ}
    {f g : ∀ r, Word A r → ℝ}

private theorem higher (hk : 0 < k) (x : ℝ) : x^2 ≤ 1 + |x|^(2*k) := by
  rw [← sq_abs]
  rcases le_total |x| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h (show 2 ≤ 2*k by omega)).trans (le_add_of_nonneg_left zero_le_one)

theorem wall_bound (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (hk : 0 < k) {B : ℝ} {b : ℕ} (hB : 0 < B)
    (hf : (table p hp (box n \ box m)).mean
      (fun z => |boundary p (box n) (box m) (energy f n) z|^(2*k)) ≤ B*(1+(n:ℝ))^b)
    (hg : (table q hq (box n \ box m)).mean
      (fun z => |boundary q (box n) (box m) (energy g n) z|^(2*k)) ≤ B*(1+(n:ℝ))^b) :
    Meet.Mixing.second q (box n \ box m) (wall p q m n f g) ≤ (4+6*B+1)*(1+(n:ℝ))^b := by
  let W := box n \ box m
  let P := table q hq W
  let F := sharp p q W (boundary p (box n) (box m) (energy f n))
  let G := boundary q (box n) (box m) (energy g n)
  have hx : 1 ≤ 1+(n:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hx' : 1 ≤ (1+(n:ℝ))^b := one_le_pow₀ hx
  refine le_trans (Real.sqrt_le_sqrt ?_) (root_bound hx (show 0 ≤ 4+6*B by positivity) b)
  have h₀ : P.mean (fun y => |F y|^(2*k)) ≤ 2*(B*(1+(n:ℝ))^b) :=
    (Interior.sharp_moment hp hq W (show 0 < 2*k by omega)
      (boundary p (box n) (box m) (energy f n))).trans (mul_le_mul_of_nonneg_left hf zero_le_two)
  change P.mean (fun y => (F y - G y)^2) ≤ _
  have h₁ : P.mean (fun y => |G y|^(2*k)) ≤ B*(1+(n:ℝ))^b := hg
  calc
    _ ≤ P.mean (fun y => 2*(2+(|F y|^(2*k)+|G y|^(2*k)))) := by
      refine P.mean_mono fun y => ?_
      linarith only [sq_nonneg (F y+G y),higher hk (F y),higher hk (G y)]
    _ ≤ _ := by
      rw [P.mean_const_mul,P.mean_add,P.mean_const,P.mean_add]
      linarith only [h₀,h₁,hx']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
