module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Original
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same physical shift transports inner and exterior support.
Cells in the thin boundary layer may be dropped from the exterior test. -/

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

open Layout (cell depth bias inner outer)
open Stress.Fixed.Construction.Mesh.Root.Block (width region)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Band (domain)
variable {p : Site} {d j : ℕ} {Y}

theorem Kernel.Uses.near (h : Y.Uses ↑(Layout.inner m j d p)) (y : Site) (f : I → ℝ) :
    DependsOn (Y.value P f ∘ StatisticalMechanics.shift (-y))
      ↑(region (Layout.bias m j d L p y) (combine (Layout.cell m j d) L) (box (Layout.reach m j d/2))) := by
  intro σ τ he
  apply h.inside P f
  intro i hi
  have hh := (Layout.lifted (m := m) (j := j) (d := d) (L := L) (p := p) (y := y)
    (n := Layout.reach m j d/2)).mpr hi
  rw [sub_eq_neg_add] at hh
  exact he _ hh

theorem Kernel.Uses.far (h : Y.Uses (Layout.outer m j d p : Set Site)ᶜ) (y : Site) (f : I → ℝ) :
    DependsOn (Y.value P f ∘ StatisticalMechanics.shift (-y))
      (region (Layout.bias m j d L p y) (combine (Layout.cell m j d) L) (domain (Layout.reach m j d)) : Set Site)ᶜ := by
  intro σ τ he
  apply h.outside P f
  intro i hi
  refine he (-y+i) (fun hh => hi ?_)
  apply (Layout.lifted (m := m) (j := j) (d := d) (L := L) (p := p) (y := y)
    (n := Layout.reach m j d)).mp
  rw [sub_eq_neg_add]
  exact Block.region_mono (Critical.Cut.box_subset (Nat.sub_le _ _)) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
