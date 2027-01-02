module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Rated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Absorb all report errors at the longest horizon before choosing a starting cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {l : ℕ} {H K H' K' δ : ℝ} {f : P.I → Direction}

namespace Fee

variable {t : ℕ} {e : ℝ}

structure Paid (d : Fee κ) (K H e : ℝ) : Prop where
  nonneg : 0 ≤ e
  bound : K*(d.m*((1+d.u.L)*d.ξ)) + 2*H*d.ξ ≤ e*d.a.r^d.m

def rate (d : Fee κ) (B : ℝ) := B^3*d.a.r

def top (d : Fee κ) (K z e : ℝ) := K*(d.a.T*z)+e

def cut (d : Fee κ) (K e : ℝ) :=
  ((Fintype.card κ:ℝ)*(d.top K d.u.M e*5))/d.a.r

theorem Paid.close (h : d.Paid K H e) (hk : 0 ≤ K) (ht : t ≤ d.m) (z : ℝ) :
    K*d.total z t + 2*H*d.ξ ≤ d.top K z e*d.a.r^t := by
  have he := mul_nonneg (zero_le_one.trans d.u.reserve.rate.scale) d.positive
  have hi := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) he) hk
  have ho := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d.a.pos.le d.a.small ht) h.nonneg
  unfold top total
  linarith only [hi,ho,h.bound]

theorem cut_mul (d : Fee κ) (K e : ℝ) (hi : i < n) :
    (Fintype.card κ:ℝ)*((d.top K d.u.M e*d.a.r^(n-(i+1)))*5) =
      d.cut K e * d.a.r^(n-i) := by
  conv_rhs =>
    rw [show n-i = (n-(i+1))+1 by omega,pow_succ']
    rw [cut,← mul_assoc,div_mul_cancel₀ _ d.a.pos.ne']
  ring

theorem scale_mul (d : Fee κ) (B : ℝ) (n : ℕ) (z : ℝ) :
    B^(3*n)*(z*d.a.r^n) = z*d.rate B^n := by
  rw [rate,mul_pow,pow_mul]
  ring

end Fee

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
