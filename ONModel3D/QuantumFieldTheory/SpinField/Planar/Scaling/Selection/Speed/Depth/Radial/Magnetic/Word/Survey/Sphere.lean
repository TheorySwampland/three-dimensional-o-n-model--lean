module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall

/-! Predict the raw marker on the boundary of its own cube.
The predictor is a bounded function of the inner part of the
actual tree, with no truncation or exceptional set. -/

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

def centerMark (c : Fin 2) (σ : Spin) := (P.read σ 0).mean (d c)

def surface (m g H : ℕ) (a : Signal.Mark) : Observable :=
  gibbsAverage (box (span m g H a L - 1)) (centerMark P d a.2.2) ∘
    StatisticalMechanics.shift (center 0 L a.1)

include hd in
theorem center_test (c : Fin 2) : Test (centerMark P d c) 1 :=
  ⟨Finset.measurable_sum _ fun x _ => (P.measurable 0 x).mul measurable_const,
    fun σ => (P.read σ 0).abs_mean_bound (hd c)⟩

theorem center_local (c : Fin 2) : DependsOn (centerMark P d c) (box L : Set Site) := by
  intro σ τ h
  have he : P.read σ 0 = P.read τ 0 := by
    ext x
    refine P.support 0 x fun s hs => h s ?_
    change s ∈ tile 0 L 0 at hs
    rw [tile,center,smul_zero,add_zero,Block.mem_move_box,sub_zero] at hs
    exact mem_box_norm.mpr hs
  exact congrArg (fun v : Law A => v.mean (d c)) he

include hd in
theorem surface_test (m g H : ℕ) (a : Signal.Mark) :
    Test (surface P d m g H a) 1 := by
  have ht := center_test P d hd a.2.2
  have hb : IsBoundedObservable (centerMark P d a.2.2) := ⟨ht.1,1,ht.2⟩
  refine ⟨((hb.gibbsAverage _).1.comp (StatisticalMechanics.continuous_shift _).measurable),
    fun σ => ?_⟩
  exact ht.mean (StatisticalMechanics.updateLaw betaChi (box (span m g H a L-1))
    (StatisticalMechanics.shift (center 0 L a.1) σ)).toMeasure

include hd in
theorem surface_local (m g : ℕ) (hh : 4 ≤ H) (w : List Signal.Mark) :
    LocalLegs m g H L w (fun i => surface P d m g H (w.get i)) := by
  intro i σ τ h
  let a := w.get i
  have hr := span_positive m g hh a L
  have hs := (center_local P d a.2.2).mono
    (Finset.coe_subset.mpr (Critical.Cut.box_subset (span_inside m g H L a)))
  refine wall_dependsOn hr (center_test P d hd a.2.2).1 hs (fun x hx => ?_)
  exact h _ (core_inside ((StatisticalMechanics.mem_move _ _).mpr (mem_sdiff.mp hx).1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
