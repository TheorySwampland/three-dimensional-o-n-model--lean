module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Mesh

/-! Pass the two uniform exterior estimates to the magnetic
law on the actual sequence of changing lattice couplings and
magnetic units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Recovery.Smooth.Exterior (ContinuousBound Bounded Second Pair weak_pair radius_large
  information_le local_lattice core_box outside_box)
open scoped Topology

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2}

theorem continuous :
    ∃ C > (0:ℝ), ∀ {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2},
      IsRawField S → Reheat.Realization S b a z μ → ContinuousBound μ C := by
  obtain ⟨C,hC,hc⟩ := lattice
  refine ⟨C,hC,?_⟩
  intro S b a z μ hS h r s hr hs X Y M N hX hY hM hN
  have hu : Tendsto a atTop atBot := tendsto_atBot.mpr fun t =>
    (h.fine.eventually_le_const t.property).mono fun _ ht => ht
  apply weak_pair h.field.1 X Y
  filter_upwards [((radius_large hr).comp hu).eventually (eventually_ge_atTop 1)] with i ha
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hf := (lattice_scaled hS (fun _ => z i) (a i)).1
  have hu := hX.mono (information_le _) le_rfl
  have hv := hY.mono (information_le _) le_rfl
  have hh := Recovery.Smooth.Exterior.radii (a i) hr hs
  have hb := hc (b i) _ (Detect.Row.of_band (b i)) _ _ ha hh.1 _ _ M N (hu.comp hf) (hv.comp hf)
    ((local_lattice hS (fun _ => z i) (a i) hX).mono (core_box (a i) r))
    ((local_lattice hS (fun _ => z i) (a i) hY).mono (outside_box (a i) hs')) (fun _ => hM _) (fun _ => hN _)
  have hm := (abs_nonneg _).trans (hM 0)
  have hn := (abs_nonneg _).trans (hN 0)
  rw [Pair,law,ProbabilityMeasure.toMeasure_map,
    covariance_map hu.aestronglyMeasurable hv.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable (hv.pow_const 2).aestronglyMeasurable]
  exact hb.mono hm hn (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh.2) hC.le)

theorem uniform (hS : IsRawField S) (h : Reheat.Realization S b a z μ) :
    ∃ C > (0:ℝ), Bounded μ C ∧ Second μ C := by
  obtain ⟨C,hC,hu⟩ := continuous
  have hb := (hu hS h).bounded
  exact ⟨C,hC,hb,hb.second⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior
