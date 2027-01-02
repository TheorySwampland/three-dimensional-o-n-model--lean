module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Section

/-! Normal response kernels can read a table whose first coordinate is selected by the incoming width. Joint measurability follows from the rectangle class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open scoped Classical Topology NNReal

variable {A P Q : Type} [MeasurableSpace A] [MeasurableSpace P] [MeasurableSpace Q]
    {D : Map P Q} {d : P → A}

private def classAt (d : P → A) (D : Map P Q) : Submodule ℝ (Table.Map (A × Q)) where
  carrier := {f | Measurable fun p => D (N.slice (d p) f) p}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,map_zero]
    exact measurable_const
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq,map_add]
    exact Measurable.add hf hg
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq,map_smul]
    exact Measurable.const_mul hf _

theorem measurable_section (hd : Measurable d) (h : Normal D) (f : Table.Map (A × Q)) :
    Measurable fun p => D (N.slice (d p) f) p := by
  have ht : N.Stable (classAt d D) := by
    intro u g C hu hC hl
    refine measurable_of_tendsto_metrizable (f := fun n p => D (N.slice (d p) (u n)) p)
      (fun n => hu n) (tendsto_pi_nhds.mpr fun p => ?_)
    refine N.bounded_convergence (h.measure p)
      (u := fun n => N.slice (d p) (u n)) (f := N.slice (d p) g) (C := C)
      (fun n => (N.slice_bound _ _).trans (hC n)) ?_
    intro z
    simp only [N.slice_apply]
    exact hl (d p,z)
  have he (s : Set A) (t : Set Q) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      N.test (hs.prod ht) ∈ classAt d D := by
    change Measurable fun p => D (N.slice (d p) (N.test (hs.prod ht))) p
    simp only [N.slice_prod hs ht,map_smul]
    exact ((Table.measurable (N.test hs)).comp hd).mul (Table.measurable (D (N.test ht)))
  refine N.determine (classAt d D) ht generateFrom_prod.symm isPiSystem_prod ?_ ?_ f
  · simpa only [Set.univ_prod_univ] using he Set.univ Set.univ .univ .univ
  · rintro _ ⟨s,hs,t,ht,rfl⟩ _
    exact he s t hs ht

def sectionTable (hd : Measurable d) (h : Normal D) (f : Table.Map (A × Q)) : Table.Map P :=
  Table.ofBound _ (measurable_section hd h f) (‖D‖ * ‖f‖)
    fun p => (Table.norm_eval_le (D (N.slice (d p) f)) p).trans (D.le_of_opNorm_le_of_le le_rfl (N.slice_bound _ _))

theorem sectionTable_bound (hd : Measurable d) (h : Normal D) (f : Table.Map (A × Q)) :
    ‖sectionTable hd h f‖ ≤ ‖D‖ * ‖f‖ :=
  (Table.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun p =>
    (Table.norm_eval_le (D (N.slice (d p) f)) p).trans
      (D.le_of_opNorm_le_of_le le_rfl (N.slice_bound _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
