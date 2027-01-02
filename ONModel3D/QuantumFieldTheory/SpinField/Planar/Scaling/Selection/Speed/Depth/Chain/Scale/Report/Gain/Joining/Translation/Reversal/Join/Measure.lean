module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.ArrivalSum

/-! The two pieces of a first arrival act normally on the common test. The weighted local step and the exterior integral therefore define one ordinary measure on the ambient diagram space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow Network.Flow.Room Filter MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Rates)
open Acceleration.Start
open Acceleration.Start.Local (site region)
open Acceleration.Support (Space Fiber Carrier point)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Mark.Tree (nodes)
open scoped NNReal Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {η a θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e s hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)
    {X V Y : Finset Site} {ℓ : Filter ℝ} [ℓ.NeBot]
    (hS : Intrinsic.Sample e T 0 ℓ) (ha : η.val ≤ a.val)
    (hχ : θ.val < χ.val) (hu : r/2 ≤ u) (hg : u+v < r)
    (hθ : a.val ≤ θ.val) (hV : V ⊆ X) (hy : Y ⊆ X)
    {w : Fiber G u r X} (h₀ : Carrier G u r Y w.val)
    {i j : ↥V} {l : List ↥V} {f : Table.Map (Fiber G u r X)}

local notation "Obs" => Table.Map (Fiber G u r X)
local notation "hit" => Band.responseTest A h hs hb hw hχ hu hg a
set_option maxHeartbeats 1400000

variable {x₀ : Site}

theorem response_measure (w : Fiber G u r X) (m₀ : Space G v r {x₀}) (k : ℕ) :
    ∃ μ : Space G u r X, ∀ F₀ : Obs,
      N.eval _ m₀ (hit x₀ w (fixed F₀) k) = N.eval _ μ F₀ := by
  let base : Map Flow.Family (Fiber G u r X) :=
    (N.pre (Shell.target G u r X x₀) (Shell.measurable_target ..)).comp
      (N.pre Prod.snd measurable_snd)
  have hbase : Normal base := (normal_pre _).comp (normal_pre _)
  let core := Band.localStep (Band.single A h hs hb hw v x₀) hχ (Band.passive_le hu hg) k m₀
  let edge := (Band.outer A h hs hb hw v x₀ X).run a k w
  let left := (Band.attach G u r x₀ true θ core).comp base
  have hl : Normal left := (Band.attach_normal _).comp hbase
  let right : Map (Site × Fiber G u r X) (Fiber G u r X) :=
    (N.pre (fun p : Site × Fiber G u r X => (a,p.2.val))
      (measurable_const.prodMk (measurable_subtypeVal.comp measurable_snd))).comp
      ((Band.attach G v r x₀ false χ m₀).comp base)
  have hr : Normal right := (normal_pre _).comp ((Band.attach_normal _).comp hbase)
  let μ : Space G u r X := ⟨_,hr.act edge⟩
  refine ⟨Slot.price G a.val w.val • (hl.measure (a,w.val) + μ),fun F₀ => ?_⟩
  rw [Band.responseTest,map_add,← Band.charge_eval,Band.front_eval,Band.after_eval,
    map_smul,_root_.smul_apply,map_add,_root_.add_apply,smul_eq_mul,mul_add]
  refine congrArg₂ (· + ·) rfl (congrArg (Slot.price G a.val w.val * ·) ?_)
  change N.eval _ edge _ = N.eval _ edge (right F₀)
  refine congrArg (N.eval _ edge) (Table.ext fun z => ?_)
  rw [Band.focus_at]
  change _ = N.pre (fun p : Site × Fiber G u r X => (a,p.2.val))
    (measurable_const.prodMk (measurable_subtypeVal.comp measurable_snd))
    (Band.attach G v r x₀ false χ m₀ (base F₀)) z
  rw [N.pre_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
