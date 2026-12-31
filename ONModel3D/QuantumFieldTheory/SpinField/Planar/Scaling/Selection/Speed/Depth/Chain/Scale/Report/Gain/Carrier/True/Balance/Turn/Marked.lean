module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Argument

/-! Polarized bounds and disjointness on the same posterior panel. -/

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
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
variable {U V : Word X a → ℝ} {hh : Homogeneous q}
    {v : Site} {W : Word X N → ℝ}

theorem polar_expect {I : Type} (p : Law X) (u : X → I) (d : ℕ) (W : ℕ → X → ℝ) :
    expect p u (polarSum d W) = polarSum d (fun i => expect p u (W i)) := by
  simp only [polarSum,← Fibre.response_zero p u (0 : X → ℝ),← responseLinear_apply,
    map_smul,map_sum,map_zsmul]

theorem Layout.weight (h : Layout P k (d+1) s l a w N) (hj : j ≤ d) :
    |(j:ℝ)| ≤ P.H := (abs_of_nonneg (Nat.cast_nonneg j)).trans_le (h.count (by omega))

theorem Tilt.marked_bound (he : Tilt P a w E f) (h : Layout P k (d+1) s l a w N)
    (p : Law (Word X N)) {I : Type} (u : Word X N → I)
    (hz : ∀ x, |Z x| ≤ P.H^11) (hv : ∀ x, |W x| ≤ P.H^12) (x : Word X N) :
    |singleSlot p u d E Z W x| ≤ P.H^(13*(d+2)+2) := by
  rw [singleSlot_eq]
  refine (polarSum_bound x).trans ?_
  have ht : (((range d).powerset.card:ℕ):ℝ) ≤ P.H := by
    rw [card_powerset,card_range,Nat.cast_pow,Nat.cast_ofNat]
    exact h.powers (Nat.le_succ _)
  have hb (S : Finset ℕ) (hS : S ∈ (range d).powerset) :
      ∀ x, |((S.card:ℝ) • E) x| ≤ P.H^11 :=
    scale_cap (h.weight ((card_le_card (mem_powerset.mp hS)).trans_eq (card_range _))) (he.bound h.room)
  refine le_trans (sum_le_sum (g := fun _ => P.H^(13*(d+2)+1)) ?_) ?_
  · intro S hS
    refine (P.abs_sub (response_cap P p u (d+1) (F := (S.card:ℝ) • E + Z)
      (fun t => P.abs_add (hb S hS t) (hz t)) hv x)
      (response_cap P p u (d+1) (F := (S.card:ℝ) • E)
        (fun t => (hb S hS t).trans (P.pow_mono (by decide))) hv x)).trans (P.pow_mono (by omega))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ht (P.pow_pos _).le).trans_eq (pow_succ' _ _).symm

set_option maxHeartbeats 600000 in
theorem Tilt.disjoint (he : Tilt P a w E f) (h : FrameAt P p y hq k (d+1) s l a w N)
    (hz : ∀ x, |Z x| ≤ P.H^11) (hv : ∀ x, |W x| ≤ P.H^12)
    (hV : (Outside (7*Ring.radius (4*s) (d+1)) Z ∧ ReadsOn (fun i : ↥(box N) => i.val ∈ box (4*s)) W) ∨
      (ReadsOn (fun i : ↥(box N) => i.val ∈ box (4*s)) Z ∧ Outside (7*Ring.radius (4*s) (d+1)) W)) :
    Moment (p N) k (P.err (24*(d+2)+4)) (singleSlot (p N) (terminal y) d E Z W) := by
  rw [singleSlot_eq]
  refine Moment.polar (i := 24*(d+2)+3) h.layout.order (h.layout.powers (Nat.le_succ _)) fun j hj => ?_
  exact (he.profile h.layout (h.layout.weight hj)).distant (b := fun _ => y) (V := W) (Z := Z) h.layout.order h.layout.price
    (BarrierBand.weaker h.output (Nat.le_mul_of_pos_left _ (by positivity)) (by omega)) hz hv hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
