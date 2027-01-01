module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Vacant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Sample

/-! Recover the constant insertion of the actual bare record from the same physical pairing. The bulk response is retained for a nonconstant exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Network.Volume (Space)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}

open Acceleration.Start.Transfer.RealArc (Stage column matrix sampled)
open Acceleration.Start.Transfer

variable {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

open Acceleration.Start.Transfer.RealArc (Rates)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)

theorem first_read (hE : MeasurableSet E) (ha : η.val ≤ a.val)
    (P : Table.Map (Site × Fiber G u r X)) (V : Site → Values)
    (hP : ∀ y, Slot.price G a.val y.2.val * P y = Acceleration.Start.Transfer.amount c y.2.val * V y.1 y.2.val) :
    Real.exp a.val * N.eval _ ((A.bare h hs hb hw hE X).run a 0
      (Acceleration.Support.unit G u r X)) P =
    Seam.Full.response e S v b E 0 a (Acceleration.Support.unit G u r X) V := by
  have h₀ := ((A.forward h hs hb hw hE).self_of_nhds ha
    (Acceleration.Support.unit G u r X) P V hP).tsum_eq
  have hp : Slot.price G a.val (Acceleration.Support.unit G u r X).val = Real.exp a.val :=
    price_empty G _
  have hm : Acceleration.Start.Transfer.amount c (Acceleration.Support.unit G u r X).val = 1 := by
    have h₁ : count (Acceleration.Support.unit G u r X).val.2 = 0 :=
      sum_eq_zero fun i _ => Fin.elim0 i
    rw [Acceleration.Start.Transfer.amount,h₁,pow_zero]
  rw [tsum_eq_single 0,pow_zero,one_mul,hp,hm,one_mul,add_zero] at h₀
  · exact h₀
  intro i hi
  rw [zero_pow hi,zero_mul]

theorem first_vacant (hE : MeasurableSet E) (ha : η.val ≤ a.val)
    (P : Table.Map (Site × Fiber G u r X))
    (hP : ∀ y, Slot.price G a.val y.2.val * P y = Acceleration.Start.Transfer.amount c y.2.val * V₀ 0 y.2.val) :
    Real.exp a.val * N.eval _ ((A.bare h hs hb hw hE X).run a 0
      (Acceleration.Support.unit G u r X)) P = 0 := by
  rw [first_read A h hs hb hw hE ha P (fun _ => V₀ 0) hP,response_vacant]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
