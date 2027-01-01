module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.PhysicalMass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Original
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recenter a single report at any physical lattice site. Its conditional
mass is exactly the annular likelihood of the iterated reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical MeasureTheory NonGaussian Stress.Fixed
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Chain.Scale.Report.Gain.Carrier (reader)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Report (Reads Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)

open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width center region)
open Recovery.Layer.Band.Tree (combine extent iterate)
open Recovery.Layer.Band (domain)
open Meet.Terminal (rule)
open StatisticalMechanics (shift)
open Layout (bias cell depth origin reach hub)
variable [MeasurableSpace A] [MeasurableSingletonClass A] {K : Channel (width m) A}
    {u p y : Site} {t H d j r : ℕ}

namespace Entry

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem pull_eq (L : ℕ) (z y : Site) (σ : Ω) :
    Survey.pull L z (StatisticalMechanics.shift (center 0 L z-y) σ) =
      StatisticalMechanics.shift (-y) σ := by
  funext i
  simp only [Survey.pull,StatisticalMechanics.shift]
  exact congrArg σ (by abel)

theorem sample_placed (hc : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (q : support K (t,Survey.ring u H) ⊆ S) (y : Site) (o : ↥(Survey.ring u H) → A) :
    (sample K _ q).obs P o ∘ StatisticalMechanics.shift (-y) =
      Transfer.placed (Survey.position u H) (iterate (rule hc) P t).output
        (center 0 L (width (extent m t) • u) - y) o := by
  let z := width (extent m t) • u
  funext σ
  let τ := StatisticalMechanics.shift (center 0 L z-y) σ
  have he (a : Site) :
      (reader P).read (StatisticalMechanics.shift (-y) σ) (z+a) = P.read τ a := by
    rw [← pull_eq L z y σ]
    exact Survey.pull_read P hr z a τ
  have hi := Survey.given_ring (reader P) (StatisticalMechanics.shift (-y) σ) hc P τ t u he
    (Survey.position u H o)
  rw [Equiv.symm_apply_apply] at hi
  rw [Function.comp_apply,Kernel.obs,Survey.finite_observe]
  exact hi

theorem report_placed (hc : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (q : support K (Layout.report m j d p) ⊆ S) (y : Site)
    (o : Output A (Layout.report m j d p)) :
    (sample K _ q).obs P o ∘ StatisticalMechanics.shift (-y) =
      Transfer.placed (Survey.position (Layout.origin m j d p) (Layout.reach m j d))
        (iterate (rule hc) P (Layout.depth m j d)).output (Layout.bias m j d L p y) o := by
  have he : Layout.bias m j d L p y =
      center 0 L (width (extent m (Layout.depth m j d)) • Layout.origin m j d p) - y := by
    simp only [Layout.bias,Layout.hub,Layout.cell,center,zero_add]
  rw [he]
  exact sample_placed (t := Layout.depth m j d) (u := Layout.origin m j d p)
    (H := Layout.reach m j d) P hc hr q y o

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
