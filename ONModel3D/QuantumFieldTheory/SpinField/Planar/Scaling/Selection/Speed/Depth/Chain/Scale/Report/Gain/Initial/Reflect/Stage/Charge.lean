module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Crossing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four intersection estimates for the mirror comparison, summed over both laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {x y : Layer A} {v : Parameters}
    {K M m r t R : ℕ} {θ ζ U : ℝ} {X Y : Level K}
    {j : Fin (K^2+1)} {e : Bool × Bool} {z : Site}
    {F : Frame v β x m r R θ} {G : Frame v β y m r R θ} {l : ℕ}

namespace Crossing

private theorem join_cost {a b c f g D : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hl : a ≤ v.C*c*f+D) (hr : b ≤ v.C*c*g+D) :
    a+b ≤ 2*v.C*c*(f+g)+2*D := by
  have h := mul_nonneg (mul_nonneg (zero_le_one.trans v.rates.one) hc) (add_nonneg hf hg)
  linarith only [h,hl,hr]

variable (h : Crossing F G X Y M t l ζ U j e)

include h

theorem coarse :
    both x.p x.q (box R) (F.pair Y l j e ∩ F.O) ≤
      2*v.C*v.d^(1/10:ℝ)*both x.p x.q (box R) (F.pair Y l j e) +
      2*v.C*v.d^(20*v.g)*U^2 := by
  have he : Represents (flag F.O) F.outer := fun _ => rfl
  rw [(h.pair.inter he).both_eq,h.pair.both_eq]
  have hs := h.earlier
  have hl := F.base.first.ring hs h.leap h.left h.reserve F.read_outer F.outer_small.1
  have hr := F.base.second.ring hs h.leap h.right h.reserve F.read_outer F.outer_small.2
  simpa only [Readout.total,mul_assoc] using join_cost (v := v) (Real.rpow_nonneg v.rates.pos.le _)
    (hs.read.expect_nonneg x.p) (hs.read.expect_nonneg x.q) hl hr

theorem fine (L : Passage v M x y) :
    amount y.p y.q (F.transfer L Y l j e) G.O ≤
      2*v.C*v.d^(1/10:ℝ)*both x.p x.q (box R) (F.pair Y l j e) +
      2*v.C*v.d^(20*v.g)*U^2 := by
  have he : Represents (flag G.O) G.outer := fun _ => rfl
  rw [(h.table L).amount_eq he,h.pair.both_eq]
  have hs := h.earlier
  have hl := L.first.ring hs h.leap h.left h.reserve G.read_outer G.outer_small.1
  have hr := L.second.ring hs h.leap h.right h.reserve G.read_outer G.outer_small.2
  simpa only [Readout.total,mul_assoc] using join_cost (v := v) (Real.rpow_nonneg v.rates.pos.le _)
    (hs.read.expect_nonneg x.p) (hs.read.expect_nonneg x.q) hl hr

theorem remote (i : Site) (hi : i ∈ away (box v.n) Y.bands j 0 (pole l)) :
    both x.p x.q (box R) (F.pair Y l j e ∩ fault x.p x.q F.T θ (sqrt v.d) i) ≤
      2*v.C*v.d^(1/6:ℝ)*U^2 := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp hi
  have hgap (z : Site) (hz : i ∉ moveBox z (box (Y.bands.edge j))) :
      4*((X.wall j:ℝ)+t) < dist z i := by
    rw [dist_comm]
    exact lt_of_le_of_lt (by exact_mod_cast h.advance.spare j :
      4*((X.wall j:ℝ)+t) ≤ Y.bands.edge j)
        (lt_of_not_ge fun h => hz (Equator.Window.Bridge.in_cube.mpr h))
  have hsub : moveBox i (box m) ⊆ box R :=
    fun _ hz => Critical.Cut.box_subset (by have := h.next.outer; omega)
      (Carrier.translated_box_mem hi hz)
  rw [(h.pair.inter (failure_represents hsub)).both_eq]
  have hp := h.plan
  have hl := F.base.first.fault h.earlier hp.uniform h.left h.reserve F.rare
    hp.width hp.clear (hgap _ ho) (hgap _ hn)
  have hr := F.base.second.fault h.earlier hp.uniform h.right h.reserve F.rare'
    hp.width hp.clear (hgap _ ho) (hgap _ hn)
  unfold Readout.total
  exact (add_le_add hl hr).trans_eq (by ring)

theorem alarm (L : Passage v M x y) (i : Site) (hi : i ∈ box v.n)
    (k : Fin (K^2+1)) (a : Bool × Bool) :
    amount y.p y.q (F.transfer L Y l j e) (G.event X i k a) ≤
      2*v.C*v.d^(1/5:ℝ)*both x.p x.q (box R) (F.pair Y l j e) +
      2*v.C*v.d^(20*v.g)*Wall.decay v.b i*U^2 := by
  rw [(h.table L).amount_eq (G.represents h.old hi k a),h.pair.both_eq]
  have hs := h.earlier
  have hsmall := G.test_small h.old k a i
  have hl := L.first.alarm L.lower hs h.leap h.left h.reserve (G.read X k a)
    (h.old.margin k) (h.paid k a).1 hi hsmall.1
  have hr := L.second.alarm L.lower hs h.leap h.right h.reserve (G.read X k a)
    (h.old.margin k) (h.paid k a).2 hi hsmall.2
  simpa only [Readout.total,mul_assoc] using join_cost (v := v) (Real.rpow_nonneg v.rates.pos.le _)
    (hs.read.expect_nonneg x.p) (hs.read.expect_nonneg x.q) hl hr

end Crossing

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
