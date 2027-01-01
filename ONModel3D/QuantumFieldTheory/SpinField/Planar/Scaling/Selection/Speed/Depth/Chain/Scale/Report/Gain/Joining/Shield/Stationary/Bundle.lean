module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Finer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Finer

/-! The outer decoder and the central reader both split into the
same private word on their actual input cells. The identification
holds before averaging the common field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Stationary

open MeasureTheory Critical Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Translation.Placement
open Experiment.Reading (regroup groupedReader grouped_read)
open Recovery.Smooth.Exterior.Ball (values)

variable {B : Type} [Fintype B] {m n R : ℕ} {Δ : ℝ}
    {P : Reader B} {μ : FieldLaw 2} {Z : Finset Site}
    {a : Decoder Index B} {d : Outer μ (groupedReader P Δ m) n R Z}

theorem same (ha : ∀ ω, a.law (values tests ω) = P.law ω)
    (hd : ∀ z hz ho, (d z hz ho).decoder = bundle Δ m a)
    (ω : Field 2) (z : Site) :
    (install d).read ω z = (regroup (finer Δ m 1 d a) m).read ω z := by
  have he (i : ↥(box m)) : ancestor m 1 (child m z i) = z := ancestor_child m 0 z i
  by_cases hh : z ∈ Z ∧ z ∉ box R
  · rw [Translation.Placement.external d hh.1 hh.2]
    change (d z hh.1 hh.2).decoder.law (values (d z hh.1 hh.2).image ω) = _
    rw [hd]
    refine congrArg Law.array (funext fun i => ?_)
    have hz : ancestor m 1 (child m z i) ∈ Z := (he i).symm ▸ hh.1
    have ho : ancestor m 1 (child m z i) ∉ box R := (he i).symm ▸ hh.2
    rw [finer_outside d hz ho]
    change a.law (descend Δ m i (values (d z hh.1 hh.2).image ω)) =
      a.law (tree Δ m (values (d _ hz ho).image ω) 1 (child m z i))
    rw [tree_child]
    simp only [tree,he]
  have hr : (install d).read ω z = (groupedReader P Δ m).sensor.read ω z := dite_eq_right hh
  rw [hr,grouped_read]
  refine congrArg Law.array (funext fun i => ?_)
  have hn : ¬ (ancestor m 1 (child m z i) ∈ Z ∧ ancestor m 1 (child m z i) ∉ box R) := by
    rwa [he]
  simp only [finer,dite_eq_right hn,Function.iterate_one]
  exact (ha _).symm

theorem sensor_eq (ha : ∀ ω, a.law (values tests ω) = P.law ω)
    (hd : ∀ z hz ho, (d z hz ho).decoder = bundle Δ m a) :
    install d = regroup (finer Δ m 1 d a) m := by
  have he := funext fun ω => funext (same ha hd ω)
  change (install d).read = (regroup (finer Δ m 1 d a) m).read at he
  generalize install d = R₁ at *
  generalize regroup (finer Δ m 1 d a) m = R₂ at *
  cases R₁
  cases R₂
  cases he
  rfl

end Physical.Stationary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
