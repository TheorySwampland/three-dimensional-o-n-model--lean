module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Located
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Centered

/-! Before centering keep every tiny active address. Only the unassigned placeholder is averaged over the exterior shell, so all marked histories remain those of the physical address kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Finset
open scoped Classical Topology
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

variable (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Precision.Count (Connected)
variable {H : ℝ} (v₀ : ℝ)

def balancedRoot (H : ℝ) : Bare.Rooted G u r H a₀ θ (Stage.rate G T b r d M + m₁) where
  kernel X _ _ := (E A h hs hb hw v₀ MeasurableSet.univ X).balanced
  located X _ _ := Bare.balanced_located _ (located A h hs hb hw v₀ MeasurableSet.univ X)

theorem balanced_root_visit (hx : Connected H X) (h₀ : Acceleration.Register.anchor X = 0)
    (a : Wide) (j : ℕ) (w : Precision.Seed.Mark G u r X) :
    ((balancedRoot A h hs hb hw v₀ H).kernel X hx h₀).visit a j w =
      (E A h hs hb hw v₀ MeasurableSet.univ X).visit a j w :=
  Bare.balanced_visit ..

theorem balanced_root_token (hv : u+v₀ ≤ r) (hx : Connected H X)
    (h₀ : Acceleration.Register.anchor X = 0) :
    ((balancedRoot A h hs hb hw v₀ H).kernel X hx h₀).unmarked =
      (settled A h hs hb hw MeasurableSet.univ X).unmarked :=
  (Bare.balanced_unmarked _).trans (unmarked A h hs hb hw hv MeasurableSet.univ X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
