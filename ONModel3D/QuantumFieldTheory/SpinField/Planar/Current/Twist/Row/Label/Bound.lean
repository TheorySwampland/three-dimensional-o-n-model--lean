module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Force

/-! A finite-graph lower bound for the loss on a bridge. The
smallness condition is independent of the fraction of sites in a
near block. This fraction enters only in the final constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open NonGaussian.Bridge.Chain (see)
open Scaling.Thermal.Length.Arrival (four four_nonneg)
open Jump (loss)
open scoped Classical

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (P : α → I)
    {D : Finset α} {L K R a d A B b m : ℝ} (W : Window D K) (y v : I)

theorem deficit (hq : 0 ≤ q) (hQ : q ≤ 1)
    (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hc : ∀ i ∈ D, i ∈ W.near i) (ho : W.Overlap L)
    (hp : ∀ S ∈ D.image W.near, pairs G q S P y v ≤
      R * S.card * diagonal G q S P y v)
    (hr : ∀ i ∈ D, 0 < response G q v (P i))
    (hd : ∀ i ∈ D, ∀ w ∈ W.far i, four G v (P w) (P i) (P i) q ≤ a * response G q v (P i))
    (hl : ∀ i ∈ D, ∀ u ∈ W.near i, ∀ w ∈ W.far i,
      four G v (P w) (P i) (P u) q ≤ d * response G q v (P i))
    (hs : a * (R * L) + d ≤ m / 2) :
    see G q y v (marked G q P W) ≤ m / 4 * diagonal G q D P y v := by
  have he := marked_upper G P W y v hq hQ hr hd hl
  have hu := local_rows W G q P y v hR hc ho hp
  have hn : 0 ≤ diagonal G q D P y v := Finset.sum_nonneg fun _ _ => four_nonneg ..
  linarith only [he, mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_right hs hn]

theorem bound (hq : 0 ≤ q) (hQ : q ≤ 1) (hD : D.Nonempty)
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 < B)
    (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hc : ∀ i ∈ D, i ∈ W.near i) (ho : W.Overlap L)
    (hu : ∀ i ∈ D, ∀ j ∈ D, m ≤ response G q (P i) (P j))
    (hp : pairs G q D P y v * b ≤ A * D.card * m * diagonal G q D P y v)
    (he : second G q D P y v ≤ B * D.card * b * diagonal G q D P y v)
    (hloc : ∀ S ∈ D.image W.near, pairs G q S P y v ≤
      R * S.card * diagonal G q S P y v)
    (hr : ∀ i ∈ D, 0 < response G q v (P i))
    (hd : ∀ i ∈ D, ∀ w ∈ W.far i, four G v (P w) (P i) (P i) q ≤ a * response G q v (P i))
    (hl : ∀ i ∈ D, ∀ u ∈ W.near i, ∀ w ∈ W.far i,
      four G v (P w) (P i) (P u) q ≤ d * response G q v (P i))
    (hs : a * (R * L) + d ≤ m / 2) :
    pairs G q D P y v ≤ 64 * A * B * K * loss G q D P y v := by
  refine force G P W y v hq hD hm hK hb hA hB ?_ hp he
    (deficit G P W y v hq hQ ha hR hc ho hloc hr hd hl hs)
  intro i hi
  exact rectangle_lower G q P (W.left i hi) (W.right i hi) fun u h₁ w h₂ =>
    hu w (W.second i hi h₂) u (W.first i hi h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
