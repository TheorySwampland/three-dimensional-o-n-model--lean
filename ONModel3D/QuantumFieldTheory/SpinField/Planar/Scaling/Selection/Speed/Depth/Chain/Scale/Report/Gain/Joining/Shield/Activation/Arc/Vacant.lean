module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Pairing

/-! The measured empty response is exactly the connected bulk integral. Only the unmarked reading with the actual common exterior annihilates this integrand. -/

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

theorem response_at_empty (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (S : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (b u r : ℝ) (X : Finset Site) (E : Set (Flow.Family × Space))
    (s : ℝ) (a : Wide) (V : Site → Values) :
    Seam.Full.response e S v b E s a (Acceleration.Support.unit G u r X) V =
    ∫ y' in Acceleration.Start.Local.region r X,
      Bulk.display G T b r E (V₀ s) V (column e S v s) (matrix e S s)
        (sampled (RealArc.shrink S) η x s) Flow.vacant y' := by
  have he : (Acceleration.Support.unit G u r X).val = Flow.vacant := rfl
  have h₀ : Flow.vacant.1 = 0 := rfl
  simp only [Seam.Full.response,Stage.response,Acceleration.Start.Contact.exterior,Drift.read,
    Seam.reading,he,h₀,range_zero,sum_empty,tsum_zero,sum_const_zero,mul_zero,zero_add,
    add_zero,marks_vacant]

theorem response_vacant (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (S : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (b u r : ℝ) (X : Finset Site) (E : Set (Flow.Family × Space)) (s : ℝ) (a : Wide) :
    Seam.Full.response e S v b E s a (Acceleration.Support.unit G u r X) (fun _ => V₀ s) = 0 := by
  have hw : V₀ s Flow.vacant = 1 := by
    rw [Acceleration.Start.Contact.raw,Flow.value,
      ite_eq_left (show Flow.vacant.1 = 0 from rfl)]
  rw [response_at_empty]
  simp only [bulk_vacant G T b r E hw,integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
