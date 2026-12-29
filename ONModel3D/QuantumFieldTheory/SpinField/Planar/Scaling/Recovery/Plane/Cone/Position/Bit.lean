module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
public import UniqueCFT.Entropy.StateSymmetry
import Mathlib.Tactic.FinCases

/-! Horizontal translations move the site of each digit and preserve
its depth. The same relabeling acts on finite cylinder vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (Bit place digit word data)
open Scaling.Equator.Plane.Bridge (Row hit place_zero row_weight measurable_hit)
open Scaling.Equator.Loop.Time.Light.Plane (atom atom_ae)
open Scaling.Thermal.Bond (shift_preserves)

def slide (d : Sweep.Site) : Equiv.Perm Bit :=
  (Equiv.addLeft d).prodCongr (Equiv.refl ℕ)

private theorem word_slide (d : Sweep.Site) :
    (fun ω : Bit → Bool => ω ∘ slide d) ∘ word = word ∘ shift (place d) := by
  funext σ i
  have h : place (d+i.1) = place d+place i.1 := by
    funext j
    fin_cases j <;> simp [place]
  change digit i.2 (σ (place (d+i.1))) = digit i.2 (σ (place d+place i.1))
  rw [h]

private theorem hit_slide (d : Sweep.Site) {s : Finset Bit} (x : Row s) :
    hit (relabel (slide d) s x) = shift (place d) ⁻¹' hit x := by
  unfold hit
  rw [cylinder_relabel, ← Set.preimage_comp, word_slide, Set.preimage_comp]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

include hν in
theorem invariant (d : Sweep.Site) : CylinderInvariant (data ν) (slide d) := by
  intro s x
  rw [← cylinder_relabel, row_weight, row_weight, hit_slide]
  simp only [measureReal_def]
  rw [(shift_preserves hν (place d)).measure_preimage (measurable_hit x).nullMeasurableSet]

theorem atom_slide (d : Sweep.Site) {s : Finset Bit} (x : Row s) :
    spatial hν (place d) (place_zero d) (atom ν x) =
      atom ν (relabel (slide d) s x) := by
  apply Subtype.ext
  apply Lp.ext
  have hp := shift_preserves hν (place d)
  filter_upwards [spatial_ae hν (place d) (place_zero d) (atom ν x),
    hp.quasiMeasurePreserving.ae_eq_comp (atom_ae ν x),
    atom_ae ν (relabel (slide d) s x)] with σ h₁ h₂ h₃
  rw [h₁,h₃]
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂,hit_slide]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
