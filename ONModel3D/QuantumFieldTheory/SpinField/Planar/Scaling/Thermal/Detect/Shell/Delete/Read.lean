module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Delete.Window

/-! Identification of a detached free component, at every coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Delete

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Delete
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

theorem read_full (o : ↥Ω) {X : Observable} (hx : Continuous X)
    (hs : DependsOn X (Ω : Set Site)) :
    read β o (internalBonds Ω) X = ∫ σ, X σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure := by
  rw [read, Tube.weight_internal]
  exact average_induced _ _ (Finset.Subset.refl Ω) hx hs

theorem read_cut (o : ↥Ω) (hB : B ⊆ Ω) {X : Observable} (hx : Continuous X)
    (hs : DependsOn X (B : Set Site)) :
    read β o (internalBonds Ω \ Delete.cut B) X =
      ∫ σ, X σ ∂(volumeLaw β B 0 (exterior 0)).toMeasure := by
  have h := after_cut (Finset.Subset.refl (internalBonds Ω)) hB (internal_mono hB)
    β o (continuous_sample hx) (continuous_const (y := (1 : ℝ)))
    (sample_depends hB hs) (fun _ _ _ => rfl)
  have hp := graph_pos β o (internalBonds Ω \ Delete.cut B)
  have he : average (Tube.weight β o (internalBonds Ω \ Delete.cut B)) (fun _ => 1) = 1 := by
    simp only [average, one_mul, div_self (total_pos hp.cont hp.pos).ne']
  simpa only [he, mul_one, average_induced β o hB hx hs] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Delete
end
