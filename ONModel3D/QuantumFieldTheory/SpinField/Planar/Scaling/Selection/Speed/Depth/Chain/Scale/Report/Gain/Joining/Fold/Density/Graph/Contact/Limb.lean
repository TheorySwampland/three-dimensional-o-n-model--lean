module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Attach

/-! Identify a physical limb with the exact packet of its lower template. Both its unpaired value and its value with the old graph use the same dual at every intervening sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Flow.Mark.Tree (nodes nodes_join)
open Reconcile.Dynamic (state rule evaluates)
open Room (ClearAt LocalAt Proper Enclosure bottom bottom_step)

variable [Fintype κ] (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J)
    {F} {O : Flow.Family} {g : Sphere} {N : Tuning κ}
    (hf : Fit F) (hc : ClearAt F O g) (hp : Flow.Slot.Placement F (1/3))

include hf hp

omit [Fintype κ] in
theorem inner (hq : ∃ p : ℤ, g.2.val = F.period^p) (i : Fin F.ends.count) (n : ℕ) :
    Enclosure F ((F.ends.inner i).at F.ends.unit (F.sink (n+1) g)) (F.sink n g) := by
  have hu : resize F.ratio (bottom F.ratio g (n+1)) = bottom F.ratio g n := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change F.ratio.val * (bottom F.ratio g (n+1)).2.val = _
    rw [bottom_step,mul_div_cancel₀ _ F.ratio.property.ne']
  have he := Room.core_enclosure hf hp (Room.power_bottom hq (n+1)) i
  rw [hu] at he
  exact he

theorem arm (i : Fin F.ends.count) (n : ℕ) (ha : Room.Ample F N F.bound) :
    L (state b L G F (join O (Flow.arm F.ratio F.ends.unit (F.ends.inner i) g n))) =
      reader b L G hf hc (packet b L G F.ratio (F.sink n g)
        (Flow.Mark.word J ((F.ends.inner i).at F.ends.unit (F.sink (n+1) g))) n) :=
  attach_plain b L G hf hc n (inner hf hp hc.power i n) (Pattern.plain _ _ _)
    ((ha.terminal hf hp hc).joined i n) (by rw [Room.arm_eq]; rfl)

theorem limb {r : ℕ} (a : Fin r) (i : Fin F.ends.count) (n : ℕ)
    (ha : Room.Ample F N F.bound) :
    L (state b L G F (join O (F.limb i ((O,g,a),n)))) =
      reader b L G hf hc (packet b L G F.ratio (F.sink n g)
        (Flow.Mark.word J ((F.ends.inner i).at F.ends.unit (F.sink (n+1) g))) n) :=
  arm b L G hf hc hp i n ha

theorem bare (hq : ∃ p : ℤ, g.2.val = F.period^p) (i : Fin F.ends.count) (n : ℕ) :
    state b L G F (Flow.arm F.ratio F.ends.unit (F.ends.inner i) g n) =
      packet b L G F.ratio (F.sink n g)
        (Flow.Mark.word J ((F.ends.inner i).at F.ends.unit (F.sink (n+1) g))) n := by
  have he := inner hf hp hq i n
  have hv := evaluates b L G hf he.proper.legal
  have hu := (he.wrap n).legal
  have h₁ := evaluates b L G hf hu
  let v := ((F.ends.inner i).at F.ends.unit (F.sink (n+1) g))
  let w := ring (F.sink n g) n
  have h₂ := evaluates b L G (w := join w v) hf
    (Legal.join (Room.proper_ring (Room.power_bottom hq n) n).legal he.proper.legal
      (fun j k => (Room.ring_inside (he.inside k) n j).symm))
  rw [nodes_join,Finset.union_comm] at h₂
  rw [nodes_join] at h₁
  rw [Room.arm_eq]
  change state b L G F (join w v) = _
  rw [h₂.unique h₁ hf.one F.ratio_ge,wrap b L G hf he n,hv.unique
    (Flow.Mark.Tree.evaluates_plain hf.one F.ratio_ge (Pattern.plain _ _ _) he.proper.legal
      (fun j => by rw [rule,mul_one])) hf.one F.ratio_ge]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
