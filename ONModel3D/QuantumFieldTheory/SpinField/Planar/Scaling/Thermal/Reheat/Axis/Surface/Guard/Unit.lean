module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Unit
import Mathlib.Tactic.Ring

/-! Two panels measured in one free cube may use different magnetic
units. Relabel the noise while keeping the finite spin window fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Panel

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Equator.Window
open Equator.Window.Ramp (Label truth)
open Equator.Window.Ramp.Dual (Uses Test cost)
open Equator.Window.Ramp.White
open Equator.Window.Ramp.Shell (site agrees H_eq)
open Equator.Arm.Opening.Guard.Corner (name pull name_injective name_name base_pull law_pull charge_name)
open UniqueCFT.Entropy (cmi)

variable {β : ℝ} {ν : Ramp.Channel.State} {X Z : ℝ} {U : Finset Site}

theorem site_name (i : Label) : site (name X Z i) = site i := by
  rcases i with i|j <;> rfl

theorem uses_pull {D : Finset Label} {f : Sample → ℝ} (h : Uses (agrees U) D f) :
    Uses (agrees U) (D.image (name X Z)) (f ∘ pull X Z) := by
  intro x y he
  refine h _ _ fun i hi hu => ?_
  have hh := he _ (mem_image_of_mem (name X Z) hi) (by rwa [site_name])
  rcases i with i|j <;> exact hh

theorem cost_le_name (hν : ResamplesWindow β U ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (D : Finset Label) :
    cost (agrees U) base (Ramp.White.law ν X) D ≤ cost (agrees U) base (Ramp.White.law ν Z) (D.image (name X Z)) := by
  refine Ramp.Dual.cost_le fun u hu => ?_
  have hb := base_pull hx hz
  have hl := law_pull ν hx hz
  refine le_of_eq_of_le ?_ ((Detect.Window.Ramp.Shell.bounded hν Z).le_cost (u := u.pull (pull X Z) hb.measurable)
    (uses_pull hu))
  unfold Test.value Test.logMean
  congr 1
  · rw [← hl.map_eq]
    exact integral_map hl.measurable.aemeasurable u.meas.aestronglyMeasurable
  congr 1
  nth_rewrite 1 [← hb.map_eq]
  exact integral_map hb.measurable.aemeasurable u.meas.exp.aestronglyMeasurable

theorem cost_name (hν : ResamplesWindow β U ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (D : Finset Label) :
    cost (agrees U) base (Ramp.White.law ν Z) (D.image (name X Z)) = cost (agrees U) base (Ramp.White.law ν X) D := by
  refine le_antisymm ?_ (cost_le_name hν hx hz D)
  refine (cost_le_name hν hz hx _).trans_eq ?_
  rw [image_image,show name Z X ∘ name X Z = id from funext (name_name hx hz),image_id]

theorem entropy_name (hν : ResamplesWindow β U ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (D : Finset Label) : Ramp.Shell.H ν Z U (D.image (name X Z)) = Ramp.Shell.H ν X U D := by
  rw [H_eq,H_eq,cost_name hν hx hz,sum_image (name_injective hx hz).injOn]
  simp only [site_name,charge_name ν hx hz]

theorem cmi_name (hν : ResamplesWindow β U ν) (hx : X ≠ 0) (hz : Z ≠ 0)
    (A B C : Finset Label) :
    cmi (Ramp.Shell.H ν Z U) (A.image (name X Z)) (B.image (name X Z)) (C.image (name X Z)) =
      cmi (Ramp.Shell.H ν X U) A B C := by
  unfold cmi
  simp only [← image_union,entropy_name hν hx hz]

theorem exact_cost {J P Q : Finset Site} {n : ℕ} (X : ℝ)
    (hu : neighborhood U ⊆ box n) (hj : J ⊆ U) (hp : P ⊆ U) (hq : Q ⊆ U) :
    cmi (Ramp.Shell.H (sample β n) X U) (truth P) (truth J) (truth Q) =
      Equator.Prior.cmi (sample β n) J P Q := by
  have hν : LayerBridge.Surface.InRegion β U (sample β n) :=
    Detect.Window.Ramp.Budget.Density.in_region PhaseDiagram.XY.aligned hu
  have h {A : Finset Site} (hA : A ⊆ U) :
      Ramp.Shell.H (sample β n) X U (truth A) = Equator.Prior.entropy (sample β n) A := by
    rw [Detect.Window.Ramp.Shell.spin_entropy hν X hA,Volume.entropy_interior β
      ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors hA).trans hu)]
  rw [cmi,← Ramp.truth_union,← Ramp.truth_union,← Ramp.truth_union,
    h (union_subset hp hj),h (union_subset hj hq),h hj,h (union_subset (union_subset hp hj) hq),
    Equator.Prior.cmi,union_comm P J]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Panel
end
