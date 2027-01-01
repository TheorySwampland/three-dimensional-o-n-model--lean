module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Link
import Mathlib.Tactic.Positivity

/-! Use three successive parent positions on the same axis. The first two carry all offsets, and the third fixes the orientation of the second comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection

open Filter Finset Real TreeJet WordJet PowerSeries
open Wedge (tolerance)
open scoped Classical Topology

variable {A I J O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O]
    {S : Finset Site} {U V R : Set Site} {k : ℕ} {q : Bounds k}
    {Q : Model (↥S → A)}
    {Y : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Kernel (↥S → A) O}
    {F G H L : (↥S → A) → Direction}
    {u v : I → Direction} {b c : J → Direction} {z : Direction}

variable {D : Type} {i₀ i₁ : D} {F₀ F₁ : D → (↥S → A) → Direction}
    {G₀ G₁ G₂ : (↥S → A) → Direction}

structure AxisData (q : Bounds k) (Q : Model (↥S → A))
    (Y : Kernel (↥S → A) I) (T : Kernel (↥S → A) J) (P : Kernel (↥S → A) O)
    (U V R : Set Site) (i₀ i₁ : D)
    (F₀ F₁ : D → (↥S → A) → Direction) (G₀ G₁ G₂ : (↥S → A) → Direction) : Prop where
  left : Link q Q Y T U V G₀ G₁
  right : Link q Q T P V R G₁ G₂
  zero : ∀ i, Projected q Q Y U (F₀ i) G₀
  middle : ∀ i, Projected q Q T V (F₁ i) G₁
  last : ∃ p, Arm Q P R k q.r q.s q.M q.B q.η q.E G₂ p
  signed : ∀ i, |coeff 0 (Q.law (F₀ i*G₁))-1| ≤ 1/16
  repeated : ∀ i, testNorm k q.r (Q.law (F₁ i*G₂)-Q.law (F₀ i*G₁)) ≤ q.E/2
  diagonal : ∀ i, testNorm k q.r (Q.law (F₀ i*F₁ i)-Q.law (F₀ i₀*F₁ i₀)) ≤ q.E
  reference : testNorm k q.r (Q.law (F₀ i₀*F₁ i₁)-1) ≤ q.E/2

namespace AxisData

variable (a : AxisData q Q Y T P U V R i₀ i₁ F₀ F₁ G₀ G₁ G₂)
include a

theorem branch (i : D) : testNorm k q.s (1-Q.law (F₀ i*G₁)) ≤ 1/2 :=
  a.left.near (a.zero i) (a.middle i) (a.signed i)

theorem product (i j : D) (hz : testNorm k q.r (Q.law (F₀ i*F₁ j)-z) ≤ q.E/2) :
    testNorm k q.s (Q.law (F₀ i*G₁) * Q.law (F₀ j*G₁) - z) ≤ 50*q.B^4*q.E := by
  obtain ⟨_,_,h⟩ := a.zero i
  obtain ⟨_,_,ht⟩ := a.middle j
  obtain ⟨_,hp⟩ := a.last
  have he : testNorm k q.r (Q.law (F₀ i*G₁)-Q.law (F₀ i*G₁)) ≤ q.E/2 := by
    rw [sub_self,map_zero]; exact div_nonneg q.price zero_le_two
  exact a.left.product h ht (a.left.measure h ht.parent he (a.branch i))
    (a.right.measure ht hp (a.repeated j) (a.branch j)) hz

theorem align {A₀ A₁ : Type} [Fintype A₀] [Fintype A₁]
    {Y' : Kernel (↥S → A) A₀} {T' : Kernel (↥S → A) A₁}
    {U' V' : Set Site} {f g : A₀ → Direction} {i : D}
    (h : Pair Q Y' U' k q.r q.s q.M q.B q.η q.E F G f g)
    (ht : ∃ b, Arm Q T' V' k q.r q.s q.M q.B q.η q.E H b)
    (ha : Link q Q Y' T' U' V' G H)
    (he : testNorm k q.r (Q.law (F*H)-Q.law (F₀ i*G₁)) ≤ q.E/2) :
    Q.fare Y' k q.s (f-g) ≤ 506*q.B^5*q.E := by
  obtain ⟨_,hp⟩ := ht
  refine Exchange.align (a := i) (b := i₀) (d := i₁)
    (F := fun j => Q.law (F₀ j*G₁)) (Z := fun j => Q.law (F₀ j*F₁ j))
    q.size q.price (ha.measure h hp he (a.branch i)) a.branch ?_ ?_
      (a.product i₀ i₁ a.reference)
  · intro j
    apply a.product j j
    rw [sub_self,map_zero]; exact div_nonneg q.price zero_le_two
  exact fun j => (Exchange.reduce q.small q.order _ _).trans (a.diagonal j)

end AxisData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
