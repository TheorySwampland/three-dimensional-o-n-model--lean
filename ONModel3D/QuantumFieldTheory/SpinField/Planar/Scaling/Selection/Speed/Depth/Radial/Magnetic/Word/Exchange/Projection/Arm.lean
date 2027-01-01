module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Record the small-radius self test and the large-radius exterior test on the same projected arm. The raw source is retained explicitly for the translation step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection

open Filter Finset Real TreeJet WordJet PowerSeries
open Wedge (Matches)
open WordJet.Refine (triangle)
open scoped Classical Topology

variable {A I J O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype O]
    {S : Finset Site} {U V : Set Site}
variable {Q : Model (↥S → A)} {Y : Kernel (↥S → A) I} {T : Kernel (↥S → A) J}
    {P : Kernel (↥S → A) O} {k : ℕ} {r s δ η M E B : ℝ}
    {F G H L : (↥S → A) → Direction}
    {u v : I → Direction} {b c : J → Direction} {z : Direction}

structure Arm (Q : Model (↥S → A)) (Y : Kernel (↥S → A) I)
    (U : Set Site) (k : ℕ) (r s M B η E : ℝ)
    (F : (↥S → A) → Direction) (u : I → Direction) : Prop where
  weak : TreeJet.Pair Q k r U F (report Y u) M η
  bound : ∀ i, testNorm k r (u i) ≤ B
  own : Matches Q Y k s u (fun a => Q.law (F * report Y a)) E

structure Pair (Q : Model (↥S → A)) (Y : Kernel (↥S → A) I)
    (U : Set Site) (k : ℕ) (r s M B η E : ℝ)
    (F G : (↥S → A) → Direction) (u v : I → Direction) : Prop where
  fine : Arm Q Y U k r s M B η E F u
  parent : Arm Q Y U k r s M B η E G v
  area : Wedge.area Q Y k r u v ≤ E

theorem Arm.small (h : Arm Q Y U k r s M B η E F u)
    (hs : 0 ≤ s) (hr : s ≤ r) (i) :
    testNorm k s (u i) ≤ B := (Exchange.reduce hs hr _ _).trans (h.bound i)

theorem Arm.test (h : Arm Q Y U k r s M B η E F u)
    (a : Arm Q T V k r s M B η E H b)
    (hd : Disjoint U V) (he : 4*M*η ≤ E) :
    testNorm k r (Q.law (F*H)-paired Q Y T u b) ≤ E/2 :=
  (h.weak.mul a.weak hd).close.trans (by linarith only [he])

theorem Arm.compare (h : Arm Q Y U k r s M B η E F u)
    (a : Arm Q T V k r s M B η E H b)
    (hd : Disjoint U V) (he : 4*M*η ≤ E)
    (hs : 0 ≤ s) (hr : s ≤ r) (hz : testNorm k r (Q.law (F*H)-z) ≤ E/2) :
    testNorm k s (paired Q Y T u b-z) ≤ E := by
  have hu := h.test a hd he
  rw [← neg_sub,map_neg_eq_map] at hu
  exact (Exchange.reduce hs hr _ _).trans
    ((triangle ..).trans ((add_le_add hu hz).trans_eq (by ring)))

theorem Arm.magnitude (h : Arm Q Y U k r s M B η E F u)
    (a : Arm Q T V k r s M B η E H b)
    (hd : Disjoint U V) (he : 4*M*η ≤ E) (hE : E ≤ 1) (hB : 1 ≤ B)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {τ : ℝ} (ht : τ ≤ 1)
    (hn : Q.Faithful (Y.join T) k r δ τ) :
    testNorm k r (Q.law (F*H)) ≤ 4*B^2 := by
  have hp := zero_le_one.trans hB
  have hm := right hn hδ hp hp h.bound a.bound
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Wedge.fare_le Q Y h.bound) hp) (add_nonneg zero_le_one hδ)
  have hv := mul_le_mul_of_nonneg_right hδ' (mul_nonneg hp hp)
  have hw := mul_le_mul_of_nonneg_right ht (mul_nonneg hp hp)
  have hj := map_add_le_add (testNorm k r) (Q.law (F*H)-paired Q Y T u b) (paired Q Y T u b)
  rw [sub_add_cancel] at hj
  linarith only [hm,hu,hv,hw,hj,h.test a hd he,hE,one_le_pow₀ hB (n := 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection
end
