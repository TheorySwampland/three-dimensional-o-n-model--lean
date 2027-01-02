module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Scalar

/-! At every sampled physical value a routed matched pair has the same charge, with only the input polarity remaining. -/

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

include hp hδ hsig hg hm hf in
theorem rotate_direction (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val)
    (k : Site) (j : ℕ) :
    Slot.price G a.val (chart z₀).val *
        N.eval _ ((P X).run a j (chart z₀)) (Bare.directed X k (Turn.Rigid.masked z₀ f)) =
      polarity σ.2 (chart z₀).val * (Slot.price G a.val (chart z₁).val *
        N.eval _ ((P Y).run a j (chart z₁))
          (Bare.directed Y (site σ.1 k) (Turn.Rigid.masked z₁ f'))) := by
  let L := Bare.directed X k (Turn.Rigid.masked z₀ f)
  let L' := Bare.directed Y (site σ.1 k) (Turn.Rigid.masked z₁ f')
  have he := hsig σ hg a ha hd (chart z₀) (chart z₁) hm.2 (net c a L) (net c a L')
    ⟨L,rfl⟩ ⟨L',rfl⟩ (fun i hi => routed hs.fit hg hm hf c k _ _
      (report_cube hs.fit hb.spacing hδ (chart z₀) (chart z₁) hm.2 hi))
    (fun i _ => routed hs.fit hg hm hf c k i (site σ.1 i) (.inl rfl))
  refine Trace.scalar_sample hp
    (reported_expands A h hs hb hw v₀ MeasurableSet.univ ha (chart z₀) L)
    (reported_expands A h hs hb hw v₀ MeasurableSet.univ ha (chart z₁) L') ?_ j
  filter_upwards [he] with i hi
  rw [zero_add,reported,reported,hi,Turn.Rigid.amount_match hs.fit (chart z₀).property.1
    (chart z₁).property.1 hm.2,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
