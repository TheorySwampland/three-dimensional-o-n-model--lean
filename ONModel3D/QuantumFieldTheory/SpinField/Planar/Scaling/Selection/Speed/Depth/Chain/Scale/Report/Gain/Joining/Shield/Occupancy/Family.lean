module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Band.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Band.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restriction

/-! Keep all cutoffs of one activation program together, including its restrictions and the common support invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare Mark valid)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region)
open Acceleration.Start.Transfer
open Translation.Reversal.Monomial (unassigned)
open scoped Classical NNReal
open Activation.Record (Crops Scope narrower)
open Network.Flow.Room (Ample)
open Acceleration.Start
open Acceleration.Start.Transfer.RealArc (Rates Stage)

set_option maxHeartbeats 1200000

structure ProgramFamily (V : Finset Site) (Z : Type) [Fintype Z]
    {κ : Type} (F : Frame κ) (u r : ℝ) (η θ : Wide) (B C K : ℝ) where
  program : ∀ X, Kernels ↥V Z F u r X η θ B C K
  crops : ∀ z X, Crops (record (program X)) tracked (Route.Trace.start ↥V z F u r X)
  preserves : ∀ X, Keeps (program X)
  restrict : ∀ {X Y W : Finset Site} (hx : W ⊆ X) (hy : W ⊆ Y)
    {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val),
    Scope ((record (program X)).tighten ha hb)
      ((shrink (program Y) hy).tighten ha hb) tracked tracked (nest hx) W

theorem ProgramFamily.common {κ Z : Type} [Fintype Z] {F : Frame κ} {u r B C K : ℝ}
    {η θ : Wide} {V : Finset Site} (p : ProgramFamily V Z F u r η θ B C K)
    {X Y W : Finset Site} (hx : W ⊆ X) (hy : W ⊆ Y)
    {a : Wide} (ha : η.val < a.val) (hb : a.val < θ.val) :
    let D := (shrink (p.program Y) hy).tighten ha hb
    Scope ((record (p.program X)).tighten ha hb) D tracked tracked (nest hx) W ∧
    Scope ((record (p.program Y)).tighten ha hb) D tracked tracked (nest hy) W ∧
    D.closed :=
  ⟨p.restrict hx hy ha hb,p.restrict hy hy ha hb,narrower (shrink_closed _ hy) ha hb⟩

variable {κ Z : Type} [Fintype Z] {F : Frame κ} {T : Tuning κ}
    {V : Finset Site} {C K u r b t : ℝ} {η θ : Wide} {s : ℝ≥0}
variable {G : Frame κ} {c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {sol : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {M : Rates} {m₁ : ℝ}
    (A : Seam.Full e sol hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)
    (E : Z → ↥V → Band.Input G T u r b η θ C s t) (hC : 1 ≤ C) (hτ : 0 < s)


def family : ProgramFamily V Z G u r η θ (Stage.rate G T b r d M + m₁) (Bulk.rate G T b r C)
    (Shield.Frontier.Letter.Activation.Route.fee G T b r C Z) where
  program := Band.Trace.program A h hs hb hw (Cell.choose r V) E hC hτ
  crops z X := Band.Trace.program_crops A h hs hb hw (Cell.choose r V) E hC hτ X z
  preserves := keeps A h hs hb hw E hC hτ
  restrict := by
    intro X Y W hx hy a ha ht
    exact Band.Trace.program_common A h hs hb hw (Cell.choose r V) E hC hτ hx hy ha ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
