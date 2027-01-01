module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Projection

/-! A Gibbs wall replacement preserves every marked fiber
integral, and hence all actual normalized predictions, with the
original sign amplitude restored in the measured panel. -/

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

include hd in
theorem matched_surface (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hr : Repeated L P.read) (z : Output Y w A i) :
    (∫ σ, read (singleDraw K Y w i z) σ * read (marker K Y d w i) σ ∂ν.toMeasure) =
      ∫ σ, read (singleDraw K Y w i z) σ * surface P d m g H (w.get i) σ ∂ν.toMeasure := by
  have ht := center_test P d hd (w.get i).2.2
  have hs := integral_wall_mul hν (center 0 L (w.get i).1) ⟨ht.1,1,ht.2⟩
    (exterior_input P w i z) (exterior_depends P w i hc z)
  simp_rw [marker_value P d w i hr,mul_comm (read (singleDraw K Y w i z) _)]
  exact hs

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def referenceMass (p : Letters A) (i : Index w) := mean p V (reference K Y d w i)

include hd in
theorem surface_fibers (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hr : Repeated L P.read) {b : ℝ} (hb : 0 < b) :
    Fibers K Y (fun c a => b * d c a) w ((reader P).draw ν)
      (outcome K Y w (reader P) ν) Prod.snd
      (fun i y => surface P d m g H (w.get i) y.1)
      (referenceMass (K := K) (g := g) (H := H) d w ((reader P).draw ν)) b := by
  refine project K Y (fun c a => b * d c a) w (reader P) ν
    (f := fun i σ => surface P d m g H (w.get i) σ) hb (fun _ => avoids hc g H _)
    ?_ (fun i => (surface_test P d hd m g H (w.get i)).integrable _) ?_
  · intro i
    simp only [referenceMass,Meet.Mixing.mean,reference,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  intro i z
  have hx (σ : Spin) :
      read (marker K Y (fun c a => b * d c a) w i) σ = b * read (marker K Y d w i) σ :=
    (array (reader P) V σ).mean_const_mul b (marker K Y d w i)
  rw [← matched_surface P d hd w i hν hc hr z,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [hx]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
