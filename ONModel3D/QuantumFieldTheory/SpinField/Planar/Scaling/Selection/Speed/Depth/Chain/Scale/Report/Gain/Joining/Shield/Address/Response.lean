module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Pair

/-! Sum the real contact and drift series against the actual tests on the assigned sites. -/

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
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Contact (drive coefficient)
open Acceleration.Start.Local (Row)

variable (δ : ℝ) (a : Wide)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem translated {L : Contact.Key F d → ℝ → Table.Map (Contact.Index d)} {B : ℝ}
    (J : Contact.Plan F L B t) (p : Contact.Setup F T u) (hc : 1 ≤ c)
    (hw : a₀.val < θ.val) (w : Fiber F u r X) (z : ℝ)
    (hz : ∀ i, ‖z‖ < (J.radius i : ℝ)) :
    HasSum (fun n : ℕ => z^n • (contact δ J p hc hw r X).run a n w)
      (∑ i : Contact.Key F d,
        ((correction δ p i.1 i.2 a (L i (t+z)) le_rfl X r).discount hc).run w) := by
  have h₁ (i : Contact.Key F d) :=
    ((J.series i).sum z (hz i)).mapL ((Row.reduce hc (Row.depth w)).comp
      (operator δ p i.1 i.2 a w))
  refine (hasSum_sum (s := univ) fun i _ => h₁ i).congr_fun fun n => ?_
  rw [contact_run,Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul]; rfl

omit [Nonempty κ] in
theorem contacts (hs : Contact.Setup G T u) (hc : 1 ≤ c)
    (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y) (M : Motor F T d o)
    (v : ℝ → Fin d → ℝ) {B : ℝ} (J : Contact.Plan G (drive M e v) B t)
    (hw : a₀.val < θ.val) (z : ℝ) (hz : ∀ i, ‖z‖ < (J.radius i : ℝ))
    (hv : ∀ (i : Contact.Key G d) n j, drive M e v i (t+z) (n,j,i.2) =
      v (t+z) i.2 * (Contact.coefficient M (Contact.move e.ends i.1)).form
        (Contact.raw F o a₀ x (t+z)) (n,j,i.2))
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X)) (V : Site → Values)
    (hP : ∀ y, Slot.price G a.val y.2.val * P y =
      Transfer.amount c y.2.val * V y.1 y.2.val) :
    RootPair (contact δ J hs hc hw r X) z a c w P
      (∑ i : Contact.Key G d, Contact.exterior M (Contact.raw F o a₀ x (t+z)) V (v (t+z))
        (Contact.move e.ends i.1) i.2 (fun m => atPoint δ m w) w.val) := by
  let L := Slot.price G a.val w.val •
    ((ContinuousLinearMap.apply ℝ ℝ P).comp (N.eval (Site × Fiber G u r X)))
  have h₁ := (translated δ a J hs hc hw w z hz).mapL L
  have h₂ := h₁.congr_fun (g := fun j => z^j * (Slot.price G a.val w.val *
    N.eval _ ((contact δ J hs hc hw r X).run a j w) P)) fun j => by rw [map_smul]; rfl
  unfold RootPair
  convert h₂ using 1
  rw [map_sum,Finset.mul_sum]
  exact sum_congr rfl fun i _ => (correction_read δ a w P V hP hs hc e M v i (t+z) (hv i)).symm

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem drifts {B : ℝ} {R : ℝ≥0} {L : ℝ → ℝ}
    (J : VectorSeries.Series L B R t) (hB : 1 ≤ B) (hw : a₀.val < θ.val)
    (z : ℝ) (hz : ‖z‖ < (R:ℝ)) (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (V : Site → Values) (hP : ∀ y, Slot.price G a.val y.2.val * P y =
      Transfer.amount c y.2.val * V y.1 y.2.val) :
    RootPair (drift δ G u r X J hw hB) z a c w P (L (t+z) * driftAt δ w V) := by
  have hl := ((J.sum z hz).mul_right (driftAt δ w V)).mul_left (Transfer.amount c w.val)
  refine hl.congr_fun fun j => ?_
  simp only [drift_eval,driftAt,mul_sum,smul_eq_mul]
  refine sum_congr rfl fun m _ => ?_
  split
  · rw [mul_left_comm (Slot.price ..)]
    have he : Slot.price G a.val w.val * P (atPoint δ m w,w) =
        Transfer.amount c w.val * V (atPoint δ m w) w.val := hP (atPoint δ m w,w)
    rw [he]
    ring
  simp only [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
