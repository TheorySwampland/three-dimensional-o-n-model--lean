module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Series

/-! At every tag, displacement of a visited graph agrees with the physical operation in the displaced support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000
open Filter
open scoped Topology
open Acceleration
open Acceleration.Support (slide)
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate_price)
open Scaling.Selection.Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision.Seed (relabel transmit)
variable {ι₀ : Type*} {l : Filter ι₀} [l.NeBot] {p : ι₀ → ℝ} {H : ℝ}
    (hp : Tendsto p l (𝓝[≠] 0)) {δ : ℝ}
open Precision.Seed (measurable_relabel)

local notation "P" => E A h hs hb hw δ MeasurableSet.univ

variable (hδ : u+δ ≤ r) (ht : Translates (θ := θ) e s v u r b δ l p)

include hp ht hδ in
theorem spatial_visit {z : Site} (hz : Register.shift z X = Y)
    {a : Wide} (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val) (j : ℕ)
    (w : Mark G u r X) :
    (P Y).visit a j (relabel hz w) = transmit hz ((P X).visit a j w) := by
  apply N.ext
  intro f
  let g := N.pre (Bare.track w.1) (Bare.measurable_track w.1)
    (N.pre (relabel hz) (measurable_relabel hz) f)
  let g' := N.pre (Bare.track (Register.shift z w.1)) (Bare.measurable_track _) f
  have he := ht hz a ha hd w.2 g g' (fun i hi y => by
    simp only [g,g',N.pre_apply,track_shift hz hs.fit hb.spacing hδ w.2 hi])
    (fun i _ y => by
      rw [show i+z = z+i from add_comm _ _]
      simp only [g,g',N.pre_apply]
      exact congrArg f (Bare.track_slide hz w.1 (i,y)).symm)
  have h₁ := reported_expands A h hs hb hw δ MeasurableSet.univ ha w.2 g
  have h₂ := reported_expands A h hs hb hw δ MeasurableSet.univ ha (slide hz w.2) g'
  have h₃ : Slot.price G a.val (slide hz w.2).val *
      N.eval _ ((P Y).run a j (slide hz w.2)) g' =
      1 * (Slot.price G a.val w.2.val * N.eval _ ((P X).run a j w.2) g) := by
    refine terms_eq (ℓ := Filter.map p l)
      (u := fun n => Slot.price G a.val w.2.val * N.eval _ ((P X).run a n w.2) g)
      (v := fun n => Slot.price G a.val (slide hz w.2).val *
        N.eval _ ((P Y).run a n (slide hz w.2)) g') hp ?_ j
    have hp' := hp.mono_right nhdsWithin_le_nhds
    rw [Filter.eventually_map]
    filter_upwards [he,hp'.eventually h₁,hp'.eventually h₂] with i hi hl hr
    rw [zero_add] at hl hr
    exact ⟨_,hl,by rw [one_mul,hi]; exact hr⟩
  have hprice : Slot.price G a.val (slide hz w.2).val = Slot.price G a.val w.2.val :=
    translate_price (r • embed z) G a.val w.2.val
  rw [one_mul,hprice] at h₃
  rw [transmit,N.eval_reindex,Bare.visit,Bare.visit,N.eval_reindex,N.eval_reindex]
  exact mul_left_cancel₀ (Slot.price_pos ..).ne' h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
