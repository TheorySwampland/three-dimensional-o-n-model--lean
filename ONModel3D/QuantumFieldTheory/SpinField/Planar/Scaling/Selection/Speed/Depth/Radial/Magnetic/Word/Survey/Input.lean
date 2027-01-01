module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Sphere

/-! Conditional on the spins, the likelihood of one recorded
output depends only on the exterior of the chosen Gibbs wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Recovery.Layer.Band (domain)
open StatisticalMechanics (move shift)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open scoped Classical

variable {A : Type} [Fintype A] {m g H L : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark}
local notation "Y" => shell m g H

open MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)

local notation "Spin" => SpinConfiguration 2
variable (P : Recovery.Letter.Sensor A 0 L)

open Meet.Mixing.Private (observe array)
open Meet.Mixing (mean)
open Stress.Fixed (Observable IsBoundedObservable gibbsAverage)
open Stress.Fixed.Construction (wall_dependsOn integral_wall_mul)
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Report (Law)
open scoped Classical
variable (d : Fin 2 → A → ℝ) (hd : ∀ c x, |d c x| ≤ 1)
    {ν : ProbabilityMeasure Spin} {i : Index w}

variable (w : List Signal.Mark) (i : Index w)
local notation "V" => sites K Y w
local notation "read" => observe (reader P) V

theorem exterior_input (z : Output Y w A i) :
    IsBoundedObservable (read (singleDraw K Y w i z)) := by
  refine ⟨Finset.measurable_sum _ fun x _ =>
    (Meet.Mixing.Private.measurable (reader P) V x).mul measurable_const,1,fun σ => ?_⟩
  exact (array (reader P) V σ).abs_mean_bound fun x =>
    (abs_of_pos ((draw K Y w i x).positive z)).trans_le ((draw K Y w i x).le_one z)

theorem exterior_depends (hc : Meet.Mixing.Interior K) (z : Output Y w A i) :
    DependsOn (read (singleDraw K Y w i z))
      {u | u - center 0 L (w.get i).1 ∉ box (span m g H (w.get i) L - 1)} := by
  intro σ τ h
  refine Law.array_local (focused_read K Y w i z) ?_
  intro y hy
  change P.read σ y.val = P.read τ y.val
  ext a
  exact P.support y.val a (fun u hu => h u (fun h' =>
    outside_ball hc (mem_filter.mp hy).2 hu (Critical.Cut.box_subset (Nat.sub_le _ _) h')))

theorem marker_value (hr : Repeated L P.read) (σ : Spin) :
    read (marker K Y d w i) σ =
      centerMark P d (w.get i).2.2 (StatisticalMechanics.shift (center 0 L (w.get i).1) σ) := by
  let u : ↥V := ⟨(w.get i).1,included K Y w i (by simp [support])⟩
  let f := fun j : ↥V => if j = u then d (w.get i).2.2 else fun _ : A => (1:ℝ)
  have he (x : ↥V → A) : marker K Y d w i x = ∏ j, f j (x j) := by
    rw [Fintype.prod_eq_single u (fun j h => by simp [f,h]),show f u = d (w.get i).2.2 from ite_eq_left rfl]
    rfl
  refine (congrArg (array (reader P) V σ).mean (funext he)).trans ?_
  rw [array,Law.array_factor,Fintype.prod_eq_single u (fun j h => by simp [f,h])]
  change (P.read σ (w.get i).1).mean (f u) = _
  rw [hr σ (w.get i).1]
  simp only [f,ite_eq_left rfl,centerMark]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
