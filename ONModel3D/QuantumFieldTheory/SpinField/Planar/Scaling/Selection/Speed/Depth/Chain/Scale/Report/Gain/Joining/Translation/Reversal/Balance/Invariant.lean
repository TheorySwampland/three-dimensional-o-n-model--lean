module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Average

/-! The exact addressed fixed-center program inherits cubic equivariance from the same displacements and signed measurements used for its graph evaluations. -/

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

variable (A : Seam.Full e s hK hc v u r M m₁ 0)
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
open Filter Acceleration
open Precision.Seed.Bare (position measurable_position back restore centered)
open Acceleration.Support (slide)
open Calibration.Parent.Seed.Shell renaming shell → rim
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate_price)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Mark.Tree (nodes)
variable {ι₀ : Type*} {l : Filter ι₀} [l.NeBot] {p : ι₀ → ℝ}
    (hp : Tendsto p l (𝓝[≠] 0)) (hδ : u+v₀ ≤ r)
    (ht : Translates (θ := θ) e s v u r b v₀ l p)
    {z : Site} {a : Wide}
local notation "P" => E A h hs hb hw v₀ MeasurableSet.univ
open Turn.Rigid (turning masked Covariant row_net masked_eval)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Turn.Seed (Match RowTest Invariant)
open Network.Flow.Mark.Orbit (polarity)
variable (hsig : Signed (θ := θ) e s v u r b v₀ l p)
    {σ : Group3} {z₀ : Token G u r X} {z₁ : Token G u r Y}
    (hg : X.image (site σ.1) = Y) (hm : Match σ z₀ z₁)
    {f : Table.Map (Site × Fiber G u r X)} {f' : Table.Map (Site × Fiber G u r Y)}
    (hf : RowTest a σ z₀ z₁ f f')

include hp ht hδ hsig in
theorem balanced_invariant (H : ℝ) :
    Turn.Seed.Invariant (balancedRoot A h hs hb hw v₀ H) := by
  intro σ X Y eq hx hy a ha hd j w z m f f' hf
  rw [balanced_position A h hs hb hw v₀ hp hδ ht hx ha hd,
    balanced_position A h hs hb hw v₀ hp hδ ht hy ha hd]
  exact rotate_average A h hs hb hw v₀ hp hδ hsig eq m hf hx.1 ha hd j

include hp ht hδ in
theorem balanced_visit_all (hx : Connected H X) {a : Wide}
    (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val) (j : ℕ) (w : Precision.Seed.Mark G u r X) :
    ((balancedRoot A h hs hb hw v₀ H).atSupport X hx).visit a j w =
      ((P X).balanced).visit a j w := by
  rw [balanced_visit_at A h hs hb hw v₀ hp hδ ht hx ha hd,Bare.balanced_visit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
