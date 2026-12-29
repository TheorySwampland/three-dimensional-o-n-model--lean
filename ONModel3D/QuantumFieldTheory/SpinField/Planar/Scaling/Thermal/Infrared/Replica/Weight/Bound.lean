module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Moment

/-! The unsigned sample pairing uses one envelope at each
endpoint slot. The insertion slots still distinguish the same-sign
and opposite-sign copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

variable {I J E F : Type} [Fintype I] [Fintype J]

theorem Price.mono (h : Price ν z D S P n B) (hBC : B ≤ C) :
    Price ν z D S P n C := by
  obtain ⟨I,hI,q,x,w,rfl,rfl,hx,hw,hh,hB⟩ := h
  exact ⟨_,hI,q,x,w,rfl,rfl,hx,hw,hh,hB.trans hBC⟩

namespace Layout
variable {X : Layout I E} {Y : Layout J F}

theorem Ready.single_bound (h : X.Ready ν z D n) {i j : E}
    (hi : X.weight i ≠ 0) (hj : X.weight j ≠ 0) (b : Bool) :
    Price ν z D X.domain (double (X.word i) (X.word j) b)
      (Fintype.card I * 2) (X.single i j) := by
  refine (h.slots.pair X.q (h.inside _ hi) (h.inside _ hj) b).mono ?_
  refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · split
    · exact zero_le_one.trans (h.slots.lower ..)
    exact zero_le_one
  simp only [ite_true]
  split
  · exact le_rfl
  exact h.slots.lower ..

theorem Ready.single_nonneg (h : X.Ready ν z D n) (i j : E) :
    0 ≤ X.single i j :=
  prod_nonneg fun _ _ => zero_le_one.trans (h.slots.lower ..)

theorem Ready.unit_nonneg (h : X.Ready ν z D n) (i j : E) (s : Bool) :
    0 ≤ X.unit i j s := by
  refine mul_nonneg (mul_nonneg (h.nonneg _) (h.nonneg _)) (prod_nonneg fun k _ => ?_)
  split
  · exact zero_le_one.trans (h.slots.lower ..)
  exact zero_le_one

theorem Ready.twice_nonneg (h : X.Ready ν z D n) (i j k l : E) (s : Bool) :
    0 ≤ X.twice i j k l s := by
  have hp (a x y) := zero_le_one.trans (h.slots.lower a x y)
  refine prod_nonneg fun _ _ =>
    add_nonneg (add_nonneg ?_ (mul_nonneg (hp ..) (hp ..))) (mul_nonneg (hp ..) (hp ..))
  split
  · exact mul_nonneg (hp ..) (hp ..)
  exact le_rfl

theorem Ready.square_nonneg [Fintype E] (h : X.Ready ν z D n) (s : Bool) :
    0 ≤ X.squareCost s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (h.unit_nonneg ..) (h.unit_nonneg ..)) (h.twice_nonneg ..)

theorem Ready.pair_nonneg [Fintype E] (h : X.Ready ν z D n) : 0 ≤ X.pairCost :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (h.nonneg _) (h.nonneg _)) (h.single_nonneg ..)

def sample (X : Layout I E) (Y : Layout J F) (s : Bool) (i : E) (a b : F) :=
  cosine (X.word i) * cosine (double (Y.word a) (Y.word b) s)

def order (I J : Type) [Fintype I] [Fintype J] :=
  Fintype.card I * 2 + Fintype.card J * 4

theorem sample_bound (hν : Active ν) (hz : 0 ≤ z)
    (hX : X.Ready ν z D 1) (hY : Y.Ready ν z D 2)
    (hf : Apart ν z D X.domain Y.domain) {i j : E} {a b c d : F}
    (hi : X.weight i ≠ 0) (hj : X.weight j ≠ 0)
    (ha : Y.weight a ≠ 0) (hb : Y.weight b ≠ 0)
    (hc : Y.weight c ≠ 0) (hd : Y.weight d ≠ 0) (s : Bool) :
    z^(order I J) * expectation ν (X.sample Y s i a b * X.sample Y s j c d) ≤
      rate (order I J) D * (X.single i j * Y.twice a b c d s) :=
  moment hν hz hX.slots.one hf (hX.single_bound hi hj)
    (hY.slots.four Y.q (hY.inside _ ha) (hY.inside _ hb) (hY.inside _ hc) (hY.inside _ hd) s)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
