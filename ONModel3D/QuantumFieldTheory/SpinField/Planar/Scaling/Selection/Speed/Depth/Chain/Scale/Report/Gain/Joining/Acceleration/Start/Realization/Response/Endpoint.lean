module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Contact
import Mathlib.Tactic.Ring

/-! Express the two signed counterterms by the physical chain sums at every sufficiently close real parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Start.Contact (End sign coefficient output)
open Joint.Density (paid)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (Z : Motor F T d o) (ha : Ample F T F.bound) (hf : Fit F)
local notation "H" => F.halo T Z.density Z.density_weight Z.zeroth Z.zeroth_weight
local notation "K₀" => F.contactTerm T Z.dual Z.dual_weight H Z.near
  Z.near_weight Z.zeroth Z.first Z.zeroth_weight Z.first_weight
local notation "U" => Z.soft.form

include e ha hf

theorem endpoint :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ (p : Rooted) (k : End F) (j : Fin d) (c₀ : ℝ),
      HasSum (fun n : ℕ => sign k * F.ratio.val^n *
        (c₀ * (coefficient Z k).form (R τ) (n,p.2.2,j)) * R τ (output F T k n p))
        (c₀ * (K₀ (some k)).form (R τ) (p,j) * U (R τ) ()) := by
  have hk := ha.bounds.one
  filter_upwards [tally e (F.read o (F.husk T) (F.measurable_husk T)) F.remain Z.zeroth
      Z.zeroth_weight,eventually_all.mpr fun i =>
    tally e (F.read o (F.stem T i) (F.measurable_stem T i)) F.remain Z.first Z.first_weight]
    with τ hc hi p k j c₀
  cases k with
  | inl i =>
    have ht := hc (p.1,p.2.1,i) (ha.husk_price p.1 p.2.1 i)
    rw [Frame.contactTerm,paid (R τ) _ _ _ _ _ (Room.same_weight (F.rest d)
      (m := fun _ => -1) (p := (p,j)) (by rw [abs_neg,abs_one]; exact hk))]
    change HasSum _ (c₀ * (-1 * ((F.husks T Z.zeroth Z.zeroth_weight).form
      (R τ) (p.1,p.2.1,i) * Z.near.form (R τ) (.inr i,p.2.2,j))) * U (R τ) ())
    refine ((((ht.mul_right _).mul_left _).mul_left _).mul_right _).congr_fun fun n => ?_
    have hw : (F.read o (F.husk T) (F.measurable_husk T)).form (R τ) ((p.1,p.2.1,i),n) =
        R τ (F.husk T ((p.1,p.2.1,i),n)) := rfl
    rw [Start.Contact.point_form,sign,output,hw]
    ring
  | inr i =>
    have ht := hi i p (ha.stem_price hf p.1 p.2.1 p.2.2 i)
    rw [Frame.contactTerm,paid (R τ) _ _ _ _ _ (Room.same_weight (F.rest d)
      (m := fun _ => 1) (p := (p,j)) (abs_one.trans_le hk))]
    change HasSum _ (c₀ * (1 * ((F.stems T i Z.first Z.first_weight).form (R τ) p *
      (Start.Contact.dual Z).form (R τ) (i,p.2.2,j))) * U (R τ) ())
    refine ((((ht.mul_right _).mul_left _).mul_left _).mul_right _).congr_fun fun n => ?_
    change 1 * F.ratio.val^n *
      (c₀ * (Z.first.form (R τ) n * (Start.Contact.dual Z).form (R τ) (i,p.2.2,j) * U (R τ) ())) *
      R τ (F.stem T i (p,n)) = _
    rw [show (F.read o (F.stem T i) (F.measurable_stem T i)).form (R τ) (p,n) =
      R τ (F.stem T i (p,n)) from rfl]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
