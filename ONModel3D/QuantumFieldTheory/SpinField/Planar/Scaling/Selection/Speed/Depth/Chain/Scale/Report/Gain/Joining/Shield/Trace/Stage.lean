module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Credit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Seam

/-! The fully tagged kernel and its clipped version use the same contact terms, chart, and private label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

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


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

def body (X : Finset Site) :
    Body I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (fee G T b r C Z) where
  ordinary S := A.bare h hs hb hw (R.measurable S none) X
  marked := patch R E hb hτ hw hC X
  ordinary_priced S := A.natural h hs hb hw (R.measurable S none) X
  marked_priced := priced R E hb hτ hw hC X

def full (X : Finset Site) :
    Kernels I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (Bulk.rate G T b r C)
      (fee G T b r C Z) where
  ordinary S := A.bare h hs hb hw (R.measurable S none) X
  localPart S i z := issue R (E z) hb hτ hw hC S i
  ordinary_priced S := A.natural h hs hb hw (R.measurable S none) X
  local_priced S i z := natural R (E z) hb hτ hw hC S i
  positive := (patch R E hb hτ hw hC X).positive
  total a _ _ j S w := collect hC a j S w X
    (fun i z => issue R (E z) hb hτ hw hC S i)
    (fun z => Route.credit R (E z) hb hτ hw hC a j S Sᶜ w)

theorem full_forget (X : Finset Site) (a : Wide) (j : ℕ) (w : State I Z G u r X)
    (f : Table.Map (Label.State I Z G u r X)) :
    Scaling.Selection.Letter.Period.Magnetic.N.eval _
      ((record (full A h hs hb hw R E hC hτ X)).run a j w)
      (Scaling.Selection.Letter.Period.Magnetic.N.pre forget measurable_forget f) =
    Scaling.Selection.Letter.Period.Magnetic.N.eval _
      ((body A h hs hb hw R E hC hτ X).record.run a j (forget w)) f := by
  simp only [record,full,run,lift,Precision.Seed.Bare.visit,body,Body.record,Patch.total,
    Patch.original,Patch.update,Label.keep,patch,forget,map_add,_root_.add_apply,
    map_sum,_root_.sum_apply,Scaling.Selection.Letter.Period.Magnetic.N.eval_reindex]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => sum_congr rfl fun z _ => ?_)
  · refine congrArg (Scaling.Selection.Letter.Period.Magnetic.N.eval _ _) (Table.ext fun y => ?_)
    simp [Scaling.Selection.Letter.Period.Magnetic.N.pre_apply,Precision.Seed.Bare.track,forget]
  refine congrArg (Scaling.Selection.Letter.Period.Magnetic.N.eval _ _) (Table.ext fun y => ?_)
  simp [Scaling.Selection.Letter.Period.Magnetic.N.pre_apply,Precision.Seed.Bare.track,forget]

def reduced (hYX : Y ⊆ X) :
    Kernels I Z G u r X a₀ θ (Stage.rate G T b r d M + m₁) (Bulk.rate G T b r C)
      (fee G T b r C Z) where
  ordinary S := A.bare h hs hb hw (measured r Y (R.measurable S none)) X
  localPart S i z := selected R (E z) hb hτ hw hC Y S i
  ordinary_priced S := A.natural h hs hb hw (measured r Y (R.measurable S none)) X
  local_priced S i z := Bulk.natural hb (measured r Y (R.measurable S (some i)))
    (E z i).expansion hτ (E z i).law hw hC X
  positive := (patch R E hb hτ hw hC X).positive
  total a _ _ j S w := by
    have hb' : budget G Y w.val ≤ budget G X w.val :=
      add_le_add (Nat.cast_le.mpr (card_le_card hYX)) le_rfl
    refine (collect hC a j S w Y (fun i z => selected R (E z) hb hτ hw hC Y S i)
      (fun z => credit R (E z) hb hτ hw hC hYX a j S Sᶜ w)).trans ?_
    exact mul_le_mul_of_nonneg_right hb' (pow_nonneg (patch R E hb hτ hw hC X).positive _)

theorem cheap (hYX : Y ⊆ X) :
    Cheap (reduced A h hs hb hw R E hC hτ hYX) Y where
  direct S := full_cost A h hs hb hw (R.measurable S none) hYX
  marked a _ _ j S w := collect hC a j S w Y
    (fun i z => selected R (E z) hb hτ hw hC Y S i)
    (fun z => credit R (E z) hb hτ hw hC hYX a j S Sᶜ w)

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
