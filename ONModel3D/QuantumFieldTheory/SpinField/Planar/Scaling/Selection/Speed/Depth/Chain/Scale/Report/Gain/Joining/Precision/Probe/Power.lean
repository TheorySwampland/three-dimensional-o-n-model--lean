module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Emission

/-! Resolve each exterior power into color words before passing to the closed image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
variable {ι : Type} {Y : ι → Field 2 → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ.toMeasure)
    (A : Submodule ℝ (ι → ℝ))

open Stress.Shear.Net.Law (memLp_product)
open Letter.Period.Magnetic.Initial (channels)

def part (f : SpinTest 2) {n : ℕ} (c : Fin n → Fin 2) (ω : Field 2) :=
  ∏ i, ω (componentTest (c i) (channels f (c i)))

theorem part_sum (f : SpinTest 2) (n : ℕ) (ω : Field 2) :
    (∑ c : Fin n → Fin 2, part f c ω) = (ω f)^n := by
  have he : ω f = ∑ j : Fin 2, ω (componentTest j (channels f j)) := by
    rw [← map_sum]
    exact congrArg ω (sum_component_project f).symm
  rw [he]
  simpa only [part,prod_const,card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin n => Fin 2)
      (fun _ j => ω (componentTest j (channels f j)))).symm

include hm hY in
theorem powers (f : SpinTest 2) (n : ℕ)
    (h : ∀ c : Fin n → Fin 2, moment μ Y (part f c) ∈ A) :
    moment μ Y (fun ω => (ω f)^n) ∈ A := by
  have he : moment μ Y (fun ω => (ω f)^n) =
      ∑ c : Fin n → Fin 2, moment μ Y (part f c) := by
    funext i
    rw [Finset.sum_apply]
    dsimp only [moment]
    have hp (c : Fin n → Fin 2) : MemLp (part f c) 2 μ.toMeasure :=
      memLp_product hm.products (fun j => componentTest (c j) (channels f (c j)))
    rw [← integral_finsetSum _ (fun c _ => show Integrable (fun ω => Y i ω * part f c ω) μ.toMeasure from
      (hY i).integrable_mul (hp c))]
    exact integral_congr_ae (.of_forall fun ω => by dsimp only; rw [← mul_sum,part_sum])
  rw [he]
  exact A.sum_mem fun i _ => h i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
