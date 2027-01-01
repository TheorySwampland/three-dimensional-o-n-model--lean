module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked.Jet

/-! The final projection selects exactly the fully occupied marks, then evaluates both summable series on their original normal tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked


open Finset
open scoped Classical
open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)
open Precision.Seed (Bare Mark)
open Precision.Seed.Bare (track)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    {n k : ℕ}

open Precision.Seed (Inputs jet row row_eval coeff value completeTag project)
open Turn.Seed (equal_card paired_drop)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Inputs V (N (Mark F u r X))} {Q : Inputs V (N (Mark F u r Y))}
    (h : Turn.Seed.Moves g D E) (S : Source F u r θ V) {v : V}
    (e : X.image (site g.1) = Y)
    (hv : ∀ l m, Related θ g (P l m (fun _ => v)) (Q l m (fun _ => v)))

include e in
theorem project_marked {μ : N (Mark F u r X)} {ν : N (Mark F u r Y)}
    (h : Related a g μ ν) : Paired a g (project F u r X μ) (project F u r Y ν) := by
  apply Turn.Seed.paired_iff.mpr
  intro f v hv
  rw [project,project,N.eval_push,N.eval_push]
  refine h _ _ fun p q hp => ?_
  have hh : p.1 = X ↔ q.1 = Y := by
    have hs := image_injective (site g.1).injective
    exact ⟨fun he => hp.1.symm.trans ((congrArg _ he).trans e),
      fun he => hs (hp.1.trans (he.trans e.symm))⟩
  simp only [N.pull_apply,completeTag,hh]
  split
  · simp only [one_mul]
    exact hv _ _ hp.2
  simp

include h hv e

theorem row_turn (l n : ℕ) :
    Paired η g (row (D.recipe S) P n l (fun _ => v))
      (row (E.recipe S) Q n l (fun _ => v)) := by
  rw [row_eval,row_eval]
  refine paired_sum fun k hk => Paired.smul ?_ _
  have hh := jet_turn h e hv l k (n-l-k) (n := n) (by have := mem_range.mp hk; omega)
  simp only [Bare.recipe,ContinuousLinearMap.comp_apply,← equal_card e]
  exact paired_drop (width_lower ..) (project_marked e hh)

theorem coeff_turn (t : ℝ) (n : ℕ) :
    Paired η g (coeff (D.recipe S) P (t,v) n) (coeff (E.recipe S) Q (t,v) n) := by
  simp only [coeff,Precision.Seed.series,Start.collect_eval]
  exact paired_sum fun l _ => Paired.smul (row_turn h S e hv l n) _

theorem value_turn (t : ℝ)
    (hx : Summable (coeff (D.recipe S) P (t,v)))
    (hy : Summable (coeff (E.recipe S) Q (t,v))) :
    Paired η g (Precision.Seed.value (D.recipe S) P (t,v)) (Precision.Seed.value (E.recipe S) Q (t,v)) := by
  intro L R hL hR hr
  rw [Precision.Seed.value,Precision.Seed.value,L.map_tsum hx,R.map_tsum hy]
  exact tsum_congr fun n => coeff_turn h S e hv t n _ _ hL hR hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
