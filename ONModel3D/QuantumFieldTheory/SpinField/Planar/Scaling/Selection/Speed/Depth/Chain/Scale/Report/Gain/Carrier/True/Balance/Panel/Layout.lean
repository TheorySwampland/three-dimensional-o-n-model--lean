module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Replace

/-! Two nested scales suffice for all pairs. The smaller one excludes distant changes, and the larger one carries every near pair under translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
open Meet.Taylor (table)
open MeasureTheory Reference
variable [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {b c : Site → X → B} {u : Site}
    {E F G Z : Word X N → ℝ} {w : ℕ}

structure Layout (P : Precision) (k d s l a w N : ℕ) : Prop where
  order : 0 < k
  large : 16 ≤ s
  close : 20*Ring.radius (4*s) d ≤ l
  roomy : 20*Ring.radius (4*l) d ≤ a
  edge : 7*Ring.radius (4*l) d ≤ w
  cover : l+a ≤ N
  size : Within P N
  price : Fibre.Budget P d

theorem Layout.levels (h : Layout P k d s l a w N) :
    16 ≤ s ∧ 4*s ≤ l ∧ 4*l ≤ a ∧ l+a ≤ N ∧
      7*Ring.radius (4*s) d ≤ w ∧ 9*Ring.radius (4*s) d ≤ a ∧
      7*Ring.radius (4*s) d ≤ N := by
  have h₁ := h.close
  have h₂ := h.roomy
  have h₃ := h.edge
  have h₄ := h.cover
  have h₅ := Ring.radius_le (4*s) d
  have h₆ := Ring.radius_le (4*l) d
  exact ⟨h.large,by omega,by omega,h₄,by omega,by omega,by omega⟩

theorem Layout.near_move (h : Layout P k d s l a w N) (hz : z ∈ box l) :
    StatisticalMechanics.move z (box a) ⊆ box N := move_inside hz h.cover

theorem Layout.home_move (h : Layout P k d s l a w N) :
    StatisticalMechanics.move 0 (box l) ⊆ box N := by
  rw [Tier.move_zero]
  exact box_subset ((Nat.le_add_right _ _).trans h.cover)

theorem Layout.lower (h : Layout P k d s l a w N) (hd : i ≤ d) (hu : Fibre.Budget P i) :
    Layout P k i s l a w N :=
  ⟨h.order,h.large,(Nat.mul_le_mul_left _ (Ring.radius_mono _ hd)).trans h.close,
    (Nat.mul_le_mul_left _ (Ring.radius_mono _ hd)).trans h.roomy,
    (Nat.mul_le_mul_left _ (Ring.radius_mono _ hd)).trans h.edge,h.cover,h.size,hu⟩

structure FrameAt (P : Precision) (p : Marginals X) (y : X → A)
    (hq : ∀ S x, 0 < entries q S x) (k d s l a w N : ℕ) : Prop where
  layout : Layout P k d s l a w N
  coherent : Coherent p
  send : ∀ n, Image (p n) (table q hq (box n)) (terminal y)
  output : BarrierBand P (p N) (fun _ => y) (2^d*k) s

theorem BarrierBand.weaker {p : Law (Word X N)} (h : BarrierBand P p b i s)
    (hk : k ≤ i) (hr : s ≤ r) : BarrierBand P p b k r := by
  intro m n hn hm hw
  exact h.get hk (hr.trans hn) hm hw

theorem FrameAt.near (h : FrameAt P p y hq k d s l a w N)
    (hb : BarrierBand P (p N) b (2^d*k) s) (hz : z ∈ box l)
    (he : ViewMatch b c z a) :
    Lens P (p N) (p a) b c y (h.layout.near_move hz) k d (4*l) := by
  obtain ⟨h₁,h₂,_,h₄,_⟩ := h.layout.levels
  exact ⟨by omega,h.layout.roomy,by omega,box_subset (by omega) hz,h.layout.order,h.layout.price,
    h.coherent _,he,BarrierBand.weaker hb le_rfl (by omega),
    BarrierBand.weaker h.output (Nat.le_mul_of_pos_left _ (by positivity)) (by omega)⟩

theorem FrameAt.home (h : FrameAt P p y hq k d s l a w N)
    (hb : BarrierBand P (p N) b (2^d*k) s) (he : ViewMatch b c 0 l) :
    Lens P (p N) (p l) b c y h.layout.home_move k d (4*s) := by
  have h₁ := h.layout.large
  have h₂ := h.layout.cover
  exact ⟨by omega,h.layout.close,by omega,Critical.mem_box_norm.mpr (by simp),
    h.layout.order,h.layout.price,h.coherent _,he,BarrierBand.weaker hb le_rfl (by omega),
    BarrierBand.weaker h.output (Nat.le_mul_of_pos_left _ (by positivity)) (by omega)⟩

theorem FrameAt.lower (h : FrameAt P p y hq k d s l a w N)
    (hd : i ≤ d) (hu : Fibre.Budget P i) : FrameAt P p y hq k i s l a w N :=
  ⟨h.layout.lower hd hu,h.coherent,h.send,BarrierBand.weaker h.output
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)) le_rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
