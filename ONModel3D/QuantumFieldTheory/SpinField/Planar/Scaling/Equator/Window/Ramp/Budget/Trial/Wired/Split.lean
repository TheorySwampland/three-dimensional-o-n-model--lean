module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Split.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Fibre

/-! For the second harmonic between wired sets, a finite cover of
one endpoint costs at most the sum over ordered pairs of patches. This
includes coincident patches and permits parallel bonds and loops. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root relative integral_relative relative_weight)
open LayerBridge.Twist (pinned fixAngles continuous_fixAngles)

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype I]
    (G : NonGaussian.Bridge.Graph V E) (A B : Finset V)

theorem mode_two :
    mode G A B 2 = Split.hard (identify G (oneRoot A)) none (B.image some) := by
  let H := XY.angleWeight (identify G (oneRoot A)).charge G.coupling 1
  let fix := fixAngles (B.image some) (1 : Option V → Circle)
  have hf : Continuous fix := continuous_curry _ (continuous_fixAngles _)
  have hw : Continuous fun z => H (fix z) := (XY.continuous_angleWeight _ _ _).comp hf
  have ha : Continuous fun z => XY.re (fix z none ^ 2) * H (fix z) :=
    (XY.continuous_re.comp (((continuous_apply none).comp hf).pow 2)).mul hw
  have he (z : Option (Option V) → Circle) :
      ((XY.evaluation none / XY.evaluation (some none) : XY.Charge (Option (Option V))) ^ 2) z =
        (fix (relative V z) none) ^ 2 := by
    change (z none / z (some none))^2 = _
    simp [fix,fixAngles,relative]
  rw [mode,XY.fourier,XY.coefficient,XY.partition,Split.hard,pinned,pinned]
  simp only [relative_weight,he]
  exact congrArg₂ (· / ·) (integral_relative ha) (integral_relative hw)

theorem split_two (F : I → Finset V) (hF : ∀ i, F i ⊆ B) (hc : ∀ x ∈ B, ∃ i, x ∈ F i) :
    mode G A B 2 ≤ ∑ i, ∑ j, mode G A (F i ∪ F j) 2 := by
  simp_rw [mode_two,Finset.image_union]
  refine Split.hard_cover (identify G (oneRoot A)) none (B.image some)
    (fun i => (F i).image some) (fun i => Finset.image_mono some (hF i)) ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,hi⟩ := hc x hx
  exact ⟨i,Finset.mem_image_of_mem some hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
