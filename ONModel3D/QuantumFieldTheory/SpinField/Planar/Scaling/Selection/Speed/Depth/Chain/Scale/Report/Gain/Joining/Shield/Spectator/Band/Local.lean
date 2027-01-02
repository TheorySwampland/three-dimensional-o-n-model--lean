module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Payment

/-! A hit at a specified site only reads the terminal table on drawings
carried there. Both orders of the join use the same ambient table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Support (Carrier Fiber unit)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u v r b : ℝ} {X : Finset Site}
    {i : Site} {a θ χ η : Wide} {w : Flow.Family}
    {f g : Table.Map (Site × Fiber G u r X)} (hi : i ∈ X)
    (he : ∀ t : Fiber G u r X, Carrier G u r {i} t.val → f (i,t) = g (i,t))

include hi he

theorem payment_local (hv : v ≤ u) (hw : Carrier G u r {i} w) (first : Bool) :
    payment G v r i first a χ w (Shell.test f i) =
    payment G v r i first a χ w (Shell.test g i) := by
  refine Table.ext fun z => ?_
  change Slot.price G a.val w * N.slice (a,w) (paste G v r i first χ (Shell.test f i)) z =
    Slot.price G a.val w * N.slice (a,w) (paste G v r i first χ (Shell.test g i)) z
  rw [paste_at,paste_at]
  refine fraction_agree hw (z.property.enlarge hv (Finset.Subset.refl _)) (.inl rfl) ?_
  intro q hq
  have hX := hq.enlarge le_rfl (Finset.singleton_subset_iff.mpr hi)
  rw [Shell.test_eq f i hX,Shell.test_eq g i hX,he _ hq]

theorem probe_local (hv : v ≤ u) (z : Fiber G v r {i}) (t : Fiber G u r X)
    (ht : Carrier G u r {i} t.val) :
    Slot.price G a.val t.val * probe a χ f z t =
    Slot.price G a.val t.val * probe a χ g z t := by
  rw [probe_value,probe_value,payment_local hi he hv ht false]

variable {T : Tuning κ} {S : Set Network.Volume.Space} {D : Kernel}
open Acceleration.Start.Local (site region)

theorem fringe_local (hb : Bulk.Size G u r b) (hD : Bulk.Law G T u r b η D)
    (hS : MeasurableSet S) (ha : η.val ≤ a.val) (hv : v ≤ u) (z : Fiber G v r {i}) :
    Bulk.observed hb T a (measurable_fringe r i hS) (unit G u r X)
      (N.pre Prod.snd measurable_snd (probe a χ f z)) D =
    Bulk.observed hb T a (measurable_fringe r i hS) (unit G u r X)
      (N.pre Prod.snd measurable_snd (probe a χ g z)) D := by
  let w := unit G u r X
  let V := fringe r i S
  let Q := fun f' : Table.Map (Site × Fiber G u r X) =>
    N.pre (fun p : Site × Fiber G u r X => p.2) measurable_snd (probe a χ f' z)
  change (∫ y in region r X, Bulk.weight G T b a V w.val y *
      Bulk.placed D G T b a (Q f) w.val y) =
    (∫ y in region r X, Bulk.weight G T b a V w.val y *
      Bulk.placed D G T b a (Q g) w.val y)
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases h : (w.val,y) ∈ Bulk.domain G T ∩ V
  · refine congrArg (Bulk.weight G T b a V w.val y * ·) ?_
    unfold Bulk.placed
    apply mul_left_cancel₀ (carry_pos G false (Bulk.point G T b a w.val y)).ne'
    have hc : Carrier G u r ∅ w.val := (unit G u r ∅).property
    refine hD.agree hc h.1 ha ha _ _ ?_
    intro q hq
    have hy : site r y = i := h.2.1
    rw [hy] at hq
    have hX := hq.enlarge le_rfl (Finset.singleton_subset_iff.mpr hi)
    rw [Shell.test_eq _ _ hX,Shell.test_eq _ _ hX]
    simp only [Q,N.pre_apply]
    exact probe_local hi he hv z ⟨q,hX⟩ hq
  rw [Bulk.weight,Set.indicator_of_notMem h,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
