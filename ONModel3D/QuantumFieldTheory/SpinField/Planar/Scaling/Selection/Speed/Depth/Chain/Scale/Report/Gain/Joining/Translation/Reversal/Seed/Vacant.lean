module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Constant

/-! The empty occupancy state has a constant reverse input even when the observation set is a proper subset of the trial domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open UniqueCFT.Report (Law)
variable {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t : ℝ} {U : Finset Site}

open Route.Trace (constant restrict_atoms atoms_zero atoms_empty)
variable (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (ha : η.val < a.val) (hb : a.val < θ.val)

include d in
theorem inactive (hu : U ⊆ Z₀.zone) (t : ℝ) (n : ℕ) :
    ((record P).tighten ha hb).activation
      (atoms Z₀ 1 U (spread Z₀ (b₀.source I z Z₀.zone)) t) tracked measurable_tracked ∅ n =
      if n = 0 then vacuum a (Label.start z,∅,unit F u r Z₀.zone) else 0 := by
  let d' := d.tighten ha hb
  let ξ := spread Z₀ (b₀.source I z Z₀.zone)
  have h := source_narrow b₀ I z Z₀ P hu ha hb
  refine constant (y := atoms Z₀ 1 ∅ ξ t) measurable_tracked
    (d'.scope ∅ (empty_subset _)) (narrower (Route.Trace.closed _) ha hb)
    (d'.closed _ _) d'.quiet d'.vacant d'.initial ?_ ?_ (atoms_empty Z₀ 1 ξ t) n
  · intro l
    simpa only [inter_empty] using restrict_atoms (t := t) (f := 1) (Y := ∅) h.on_set l
  rw [atoms_zero]
  exact h.first

include d in
theorem trial_vacuum (hu : U ⊆ Z₀.zone) (t : ℝ) :
    trialRead Z₀ b₀ z P R ha hb U t ∅ =
      (series R a (vacuum a (Label.start z,unit F u r Z₀.zone)) t : ℂ) := by
  rw [trialRead,raw_empty _ _ _ _ _ _ U _ (inactive Z₀ b₀ z P d ha hb hu t)]
  unfold series
  refine congrArg Complex.ofReal (tsum_congr fun n => ?_)
  simp only [signal,vacuum,map_smul,_root_.smul_apply,N.eval_dirac,N.pre_apply]
  rfl

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
