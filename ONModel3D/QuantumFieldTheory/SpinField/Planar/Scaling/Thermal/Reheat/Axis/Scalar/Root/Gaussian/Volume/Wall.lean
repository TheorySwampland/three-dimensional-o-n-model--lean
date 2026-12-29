module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite
import ONModel3D.StatisticalMechanics.LayerBridge.Update
import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin

/-! One centered finite free cube and an update of its strict
interior suffice. The same prediction controls every off-center
reference in the spatial moment argument, uniformly in temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Infrared.Panel.White
open Equator.Window
open Contact (project transport project_continuous)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {b : Length.Band} {r n R : ℕ} {W : Ω → ℝ} {x o : Site}

def cube (b : Length.Band) (n : ℕ) := XY.freeLaw b (box (4*n))

def prediction (b : Length.Band) (W : Ω → ℝ) (n : ℕ) :=
  ∫ σ, |project b (box (n-1)) W σ| ∂(cube b n).toMeasure

theorem updates (b : Length.Band) (hn : 1 ≤ n) :
    Updates b (box (n-1)) (cube b n) := by
  have hs : neighborhood (box (n-1)) ⊆ box (4*n) :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  exact updates_iff.mpr (integral_resample_of_interior b hs 0 XY.aligned)

theorem short (b : Length.Band) (hw : Continuous W) {D S : Finset Site} (hs : S ⊆ D)
    {μ : ProbabilityMeasure Ω} (hu : Updates b D μ) :
    (∫ σ, |project b D W σ| ∂μ.toMeasure) ≤ ∫ σ, |project b S W σ| ∂μ.toMeasure := by
  have hi := (project_continuous b S hw).abs.integrable_of_hasCompactSupport
    (μ := μ.toMeasure) (.of_compactSpace _)
  rw [hu.integral hi]
  refine integral_mono ((project_continuous b D hw).abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hu.integrable hi) fun σ => ?_
  have hj := hw.integrable_of_hasCompactSupport (μ := (updateLaw b D σ).toMeasure)
    (.of_compactSpace _)
  rw [project,(LayerBridge.Exterior.updates_kernel b hs σ).integral hj]
  exact abs_integral_le_integral_abs

theorem off_center (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Length.Band) {W : Ω → ℝ} {r n : ℕ} {x o : Site},
      1 ≤ r → 2*r ≤ n → x ∈ move o (box n) → Continuous W →
      DependsOn W (box r : Set Site) →
      (∫ σ, |project b (move o (box (2*n))) (transport x W) σ|
        ∂(Spatial.reference b n o).toMeasure) ≤ D * prediction b W n := by
  obtain ⟨D,hD,hh⟩ := Stress.Fixed.Construction.WallGate.heatedPinning ht
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro b W r n x o hr hn hx hw hl
  have hd := Prediction.gap_le.mpr hx
  have hp : 1 ≤ n := by omega
  have hu : Updates b (move o (box (2*n))) (Spatial.reference b n o) := by
    have hs : neighborhood (move o (box (2*n))) ⊆ move o (box (128*n)) :=
      (Prediction.surround _ _).trans
        (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
    exact updates_iff.mpr (integral_resample_of_interior b hs 0 XY.aligned)
  have hs : move x (box (n-1)) ⊆ move o (box (2*n)) := Prediction.move_inside (by omega)
  have hT : Continuous (transport x W) := hw.comp (continuous_shift x)
  refine (short b hT hs hu).trans ?_
  let V := project b (box (n-1)) W
  let G := fun σ => |V (shift x σ)|
  have hV : Continuous V := project_continuous _ _ hw
  have hG : Continuous G := (hV.comp (continuous_shift x)).abs
  have hL : DependsOn W (box (n-1) : Set Site) :=
    hl.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega)))
  have hdep : DependsOn G (move x (box n) : Set Site) := by
    intro σ τ h
    refine congrArg (fun y : ℝ => |y|) (Contact.project_depends b _ hw hL ?_)
    intro i hi
    exact h _ ((mem_move x i).mpr (Cut.box_subset (by omega : n-1+1 ≤ n)
      (Activation.neighborhood_box _ hi)))
  have hsub : move x (box (4*n)) ⊆ move o (box (128*n)) := Prediction.move_inside (by omega)
  have hb := Length.in_band b.property
  have hh' := (Spatial.Reference.finite_box b hp hD (hh _ hb.1.le hb.2 n hp).1 hsub
    XY.aligned).weaken (le_max_right 1 D)
  have he : (∫ σ, G σ ∂(XY.freeLaw b (move x (box (4*n)))).toMeasure) =
      prediction b W n := by
    rw [prediction,cube,← integral_translate x _ hV.abs]
    rw [XY.freeLaw,XY.translate_free_volume]
    rfl
  simp_rw [Contact.project_transport b x hw]
  exact (hh' G hG (fun _ => abs_nonneg _) hdep).trans_eq (by rw [he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
end
