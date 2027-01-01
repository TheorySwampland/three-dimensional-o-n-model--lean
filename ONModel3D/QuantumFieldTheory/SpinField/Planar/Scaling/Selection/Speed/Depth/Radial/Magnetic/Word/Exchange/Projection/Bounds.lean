module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separate the choice of numerical tolerances from the geometry of a pair of physical rings. Both test radii are kept in the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection

open TreeJet WordJet PowerSeries
open Wedge (tolerance)
open scoped Classical

structure Bounds (k : ℕ) where
  r : ℝ
  s : ℝ
  M : ℝ
  B : ℝ
  η : ℝ
  E : ℝ
  τ : ℝ
  small : 0 ≤ s
  order : s ≤ r
  unit : r ≤ 1
  gap : s*(64*B^2) ≤ r
  size : 1 ≤ B
  room : B ≤ M
  price : 0 ≤ E
  cheap : E ≤ 1
  transfer : 4*M*η ≤ E
  self : ((k:ℝ)+1)*η ≤ E
  error : 0 ≤ τ
  lower : τ*M ≤ E

namespace Bounds
variable {k : ℕ} (t : Bounds k)

theorem pos : 0 ≤ t.r := t.small.trans t.order

theorem cost : 0 ≤ t.M := zero_le_one.trans (t.size.trans t.room)

theorem high : t.τ ≤ t.E :=
  (le_mul_of_one_le_right t.error (t.size.trans t.room)).trans t.lower

theorem one : t.τ ≤ 1 := t.high.trans t.cheap

theorem height : 0 ≤ t.B := zero_le_one.trans t.size

end Bounds

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {S : Finset Site}
    {Q : Model (↥S → A)} {Y : Kernel (↥S → A) I} {T : Kernel (↥S → A) J}
    {U V : Set Site} {k : ℕ} {t : Bounds k}
    {F G H : (↥S → A) → Direction}
    {u v : I → Direction} {b : J → Direction} {z : Direction}

theorem positive (h : Arm Q Y U k t.r t.s t.M t.B t.η t.E F u)
    (a : Arm Q T V k t.r t.s t.M t.B t.η t.E H b)
    (hd : Disjoint U V) (hn : Q.Faithful (Y.join T) k t.r (tolerance k) t.τ)
    (h₀ : |coeff 0 (Q.law (F*H))-1| ≤ 1/16) :
    testNorm k t.s (1-Q.law (F*H)) ≤ 1/2 :=
  branch t.size t.small t.pos t.gap
    (h.magnitude a hd t.transfer t.cheap t.size (Wedge.tolerance_pos _).le
      (tolerance_small _) t.one hn) h₀

theorem measured (h : Pair Q Y U k t.r t.s t.M t.B t.η t.E F G u v)
    (a : Arm Q T V k t.r t.s t.M t.B t.η t.E H b)
    (hd : Disjoint U V) (hn : Q.Faithful (Y.join T) k t.s (tolerance k) t.τ)
    (hx : testNorm k t.r (Q.law (G*H)-1) ≤ t.E/2)
    (hy : testNorm k t.r (Q.law (F*H)-z) ≤ t.E/2)
    (hz : testNorm k t.s (1-z) ≤ 1/2) :
    Level Q Y k t.s t.B t.E u v z :=
  h.level a hd t.transfer t.price t.size t.small t.order (Wedge.tolerance_pos _).le
    (tolerance_small _) t.high hn hx hy hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
