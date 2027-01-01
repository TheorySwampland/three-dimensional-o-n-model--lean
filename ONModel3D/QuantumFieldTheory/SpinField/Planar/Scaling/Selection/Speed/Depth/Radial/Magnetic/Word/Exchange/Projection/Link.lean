module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Align
import Mathlib.Tactic.Positivity

/-! A link compares a marked pair with the next site at the same reference distance. The two radii serve distinct purposes in choosing and propagating the scalar. -/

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

def Projected (q : Bounds k) (Q : Model (↥S → A)) (Y : Kernel (↥S → A) I)
    (U : Set Site) (F G : (↥S → A) → Direction) : Prop :=
  ∃ u v, Pair Q Y U k q.r q.s q.M q.B q.η q.E F G u v

structure Link (q : Bounds k) (Q : Model (↥S → A))
    (Y : Kernel (↥S → A) I) (T : Kernel (↥S → A) J)
    (U V : Set Site) (G H : (↥S → A) → Direction) : Prop where
  separate : Disjoint U V
  first : Q.Faithful (Y.join T) k q.r (tolerance k) q.τ
  next : Q.Faithful (Y.join T) k q.s (tolerance k) q.τ
  other : Q.Faithful (T.join Y) k q.s (tolerance k) q.τ
  base : testNorm k q.r (Q.law (G*H)-1) ≤ q.E/2

theorem Projected.parent (h : Projected q Q Y U F G) :
    ∃ v, Arm Q Y U k q.r q.s q.M q.B q.η q.E G v := by
  obtain ⟨_,v,hv⟩ := h
  exact ⟨v,hv.parent⟩

theorem Link.near (a : Link q Q Y T U V G H)
    (hf : Projected q Q Y U F G) (hg : Projected q Q T V L H)
    (h₀ : |coeff 0 (Q.law (F*H))-1| ≤ 1/16) :
    testNorm k q.s (1-Q.law (F*H)) ≤ 1/2 := by
  obtain ⟨_,_,hh⟩ := hf
  obtain ⟨_,ht⟩ := hg.parent
  exact positive hh.fine ht a.separate a.first h₀

theorem Link.measure (a : Link q Q Y T U V G H)
    (h : Pair Q Y U k q.r q.s q.M q.B q.η q.E F G u v)
    (ht : Arm Q T V k q.r q.s q.M q.B q.η q.E H b)
    (hy : testNorm k q.r (Q.law (F*H)-z) ≤ q.E/2)
    (hz : testNorm k q.s (1-z) ≤ 1/2) :
    Level Q Y k q.s q.B q.E u v z :=
  measured h ht a.separate a.next a.base hy hz

theorem Link.product (a : Link q Q Y T U V G H)
    (h : Pair Q Y U k q.r q.s q.M q.B q.η q.E F G u v)
    (ht : Pair Q T V k q.r q.s q.M q.B q.η q.E L H b c)
    {x y : Direction}
    (hx : Level Q Y k q.s q.B q.E u v x)
    (hy : Level Q T k q.s q.B q.E b c y)
    (hz : testNorm k q.r (Q.law (F*L)-z) ≤ q.E/2) :
    testNorm k q.s (x*y-z) ≤ 50*q.B^4*q.E := by
  have hh := h.parent.compare ht.parent a.separate q.transfer q.small q.order a.base
  rw [← neg_sub,map_neg_eq_map] at hh
  exact residues hx hy a.next a.other (Wedge.tolerance_pos _).le
    (tolerance_small _) q.high q.price q.size
    (h.fine.compare ht.fine a.separate q.transfer q.small q.order hz) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
