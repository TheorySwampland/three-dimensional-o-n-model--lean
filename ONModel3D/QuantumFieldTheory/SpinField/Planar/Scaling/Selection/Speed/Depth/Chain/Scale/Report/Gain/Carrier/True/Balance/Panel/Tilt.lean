module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Weight
import Mathlib.Tactic.Positivity

/-! A bounded tilt consists of the common local bulk and a bounded exterior. It allows every coefficient used to polarize a single insertion. -/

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

structure Tilt (P : Precision) (a w : ℕ) (E : Word X N → ℝ) (f : Word X s → ℝ) : Prop where
  cell : ∀ x, |f x| ≤ P.H^8
  split : ∃ G : Word X N → ℝ, Outside w G ∧ (∀ x, |G x| ≤ P.H^8) ∧ E = bulk a f + G

omit [Fintype X] in
theorem Tilt.bound (h : Tilt P a w E f) (ha : Within P a) (x : Word X N) :
    |E x| ≤ P.H^10 := by
  obtain ⟨G,_,hg,he⟩ := h.split
  rw [he]
  exact precise_bulk ha h.cell hg x

theorem Bulk.tilt {p : Law (Word X N)} (h : Bulk P p k a w 8 i E f) :
    ∃ D : Word X N → ℝ, Tilt P a w D f ∧ Moment p k (P.err i) (E-D) := by
  obtain ⟨G,hG,hg,he⟩ := h.split
  refine ⟨_,⟨h.cell,G,hG,hg,rfl⟩,?_⟩
  exact he.dom fun x => by simp only [Pi.sub_apply,Pi.add_apply,← sub_sub,le_refl]

theorem Layout.count (h : Layout P k d s l a w N) (hj : j ≤ d) : (j:ℝ) ≤ P.H := by
  refine le_trans ?_ h.price.recovery
  exact_mod_cast (hj.trans (Nat.le_succ _)).trans Nat.lt_two_pow_self.le

theorem Layout.powers (h : Layout P k d s l a w N) (hj : j ≤ d) : (2:ℝ)^j ≤ P.H :=
  (pow_le_pow_right₀ (by norm_num) (hj.trans (Nat.le_succ _))).trans h.price.recovery

theorem Layout.room (h : Layout P k d s l a w N) : Within P a :=
  h.size.lower ((Nat.le_add_left _ _).trans h.cover)

omit [Fintype X] in
theorem scale_cap {I : Type} {W : I → ℝ} {c : ℝ} (hc : |c| ≤ P.H)
    (hw : ∀ x, |W x| ≤ P.H^i) (x : I) : |(c • W) x| ≤ P.H^(i+1) := by
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,pow_succ']
  exact mul_le_mul hc (hw x) (abs_nonneg _) P.pos.le

omit [Fintype X] in
theorem Tilt.profile (he : Tilt P a w E f) (h : Layout P k d s l a w N)
    {c : ℝ} (hc : |c| ≤ P.H) :
    SplitProfile P (4*s) (7*Ring.radius (4*s) d) d (c • E) := by
  obtain ⟨G,hG,hg,hE⟩ := he.split
  obtain ⟨hs,h₁,_,_,h₂,h₃,h₄⟩ := h.levels
  rw [hE,smul_add,← bulk_smul]
  exact split_profile (by omega) (by omega) h.room (by omega) h₄ le_rfl
    (scale_cap hc he.cell) (fun x => (scale_cap hc hg x).trans (P.pow_mono (by decide)))
    (fun x y e => congrArg (c * ·) (hG.lower h₂ x y e))

omit [Fintype X] in
theorem Tilt.plain (he : Tilt P a w E f) (h : Layout P k d s l a w N) :
    SplitProfile P (4*s) (7*Ring.radius (4*s) d) d E := by
  simpa only [one_smul] using he.profile h (c := 1) (by rw [abs_one]; exact P.one)

theorem Tilt.align (he : Tilt P a w E f) (h : FrameAt P p y hq k d s l a w N)
    (hb : BarrierBand P (p N) b (2^d*k) s) (hz : z ∈ box l)
    (hm : ViewMatch b c z a) {U V : Word X a → ℝ}
    (hu : ∀ x, |U x| ≤ P.H^11) (hU : ReadsOn (fun i : ↥(box a) => i.val ∈ box (4*l)) U)
    (hv : ∀ x, |V x| ≤ P.H^12) (hV : ReadsOn (fun i : ↥(box a) => i.val ∈ box (4*l)) V)
    {α : ℝ} (hα : |α| ≤ P.H) :
    Moment (p N) k (P.err (24*(d+1)+4)) (fun x =>
      expect (p N) (terminal y) (Fibre.response (p N) (chart b) d
        (α • E + (U ∘ crop (h.layout.near_move hz))) (V ∘ crop (h.layout.near_move hz))) x -
      expect (p a) (terminal y) (reconstructed (p a) c (α • f) (4*l) d U V)
        (crop (h.layout.near_move hz) x)) := by
  obtain ⟨G,hG,hg,hE⟩ := he.split
  have hr := h.layout.roomy
  have hs := h.layout.levels.2.1
  rw [hE,smul_add,← bulk_smul]
  exact (h.near hb hz hm).zoom (by omega) h.layout.room (by omega) (scale_cap hα he.cell)
    hu hU hv hV (fun x => (scale_cap hα hg x).trans (P.pow_mono (by decide)))
    ((show Outside w (α • G) from fun x y e => congrArg (α * ·) (hG x y e)).lower h.layout.edge)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
