module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Translate

/-! A translated anchored insertion has the same positioned kernel as the physical program balanced on the original support. -/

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

include hp ht hδ in
theorem balanced_position (hx : Connected H X)
    (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val) (j : ℕ) (w : Fiber G u r X) :
    ((balancedRoot A h hs hb hw v₀ H).atSupport X hx).run a j w =
      (P X).balanced.run a j w := by
  change N.reindex (position (restore X)) (measurable_position (restore X))
    ((P (centered X)).balanced.run a j (slide (back (restore X)) w)) = _
  rw [← balanced_shift A h hs hb hw v₀ hp hδ ht (restore X)
    (Register.shift_nonempty _ hx.1) ha hd,Bare.back_slide]

include hp ht hδ in
theorem balanced_native (hx : Connected H X) :
    ((balancedRoot A h hs hb hw v₀ H).atSupport X hx).Natural := by
  intro a a' ha haa hd j w
  rw [balanced_position A h hs hb hw v₀ hp hδ ht hx (ha.trans haa) hd,
    balanced_position A h hs hb hw v₀ hp hδ ht hx ha (haa.trans hd)]
  exact Bare.balanced_natural _ (E_natural A h hs hb hw v₀ MeasurableSet.univ X)
    a a' ha haa hd j w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
