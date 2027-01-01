module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Source

/-! The empty coefficient is exactly the initial vacuum, after the same change of width as in the physical experiment. -/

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

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)
open Activation.Record (atoms vacuum)

def start (I : Type) (z : Z) (G : Frame κ) (u r : ℝ) (X : Finset Site) :
    State I Z G u r X := (Label.start z,∅,unit G u r X)

theorem first_quiet (X : Finset Site) (z : Z) :
    Quiet (low (cheap A h hs hb hw R E hC hτ (empty_subset X))) (start I z G u r X) := by
  intro a ha hd j
  have ho : (A.bare h hs hb hw (measured r ∅ (R.measurable ∅ none)) X).run a j (unit G u r X) = 0 :=
    ((stage_silent A.stage h hs hb hw (R.measurable ∅ none) X).add (seam_silent A hw X))
      a ha hd j _ rfl
  have hm (i : I) (v : Z) :=
    silent_bulk hb (R.measurable ∅ (some i)) (E v i).expansion hτ (E v i).law hw hC
      a ha hd j (unit G u r X) rfl
  simp only [low,run,reduced,selected,start,Label.start,Precision.Seed.Bare.visit,ho,hm,
    map_zero,sum_const_zero,add_zero]

theorem first_activation {J : Type} [MeasurableSpace J] [Fintype J]
    (Z₀ : Translation.Tilt J) (f : (↥Z₀.zone → J) → ℝ) (U : Finset Site)
    (ξ : Finset Site → (↥Z₀.zone → J) → N (State I Z G u r X)) (z : Z)
    (hξ : ∀ S ⊆ U, ∀ x, ∀ g : Table.Map (State I Z G u r X),
      (∀ w, tracked w = S → g w = 0) → N.eval _ (ξ S x) g = 0)
    (hv : ∑ x, f x • ξ ∅ x = vacuum θ (start I z G u r X)) (n : ℕ) :
    (record (full A h hs hb hw R E hC hτ X)).activation
      (atoms Z₀ f U ξ t) tracked measurable_tracked ∅ n =
        if n = 0 then vacuum a₀ (start I z G u r X) else 0 := by
  refine constant (y := atoms Z₀ f ∅ ξ t) measurable_tracked
    (scoped_run A h hs hb hw R E hC hτ (empty_subset X)) (closed _) (low_closed _)
    (first_quiet A h hs hb hw R E hC hτ X z) rfl ?_ ?_ ?_ (atoms_empty Z₀ f ξ t) n
  · exact empty_inter _
  · intro l
    simpa only [inter_empty] using restrict_atoms (t := t) (f := f) (Y := ∅) hξ l
  rw [atoms_zero,hv]

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
