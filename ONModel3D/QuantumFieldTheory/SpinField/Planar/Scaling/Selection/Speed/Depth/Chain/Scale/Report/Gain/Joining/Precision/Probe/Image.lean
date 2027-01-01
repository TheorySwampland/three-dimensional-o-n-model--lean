module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pass

/-! All word probabilities must use the same exterior-compatible continuous multilinear map. -/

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
open Network Network.Flow
open Acceleration.Support (Space)
open Chart.Child (Pass)
variable {κ ι : Type} {F : Frame κ} {V : Finset Site} (ℓ : ℕ) (θ : Wide)
    (hA : 1 ≤ F.protect) (hs : (Slot.scale F ℓ).val/2 < 1/2) (o : F.Tables)
local notation "r" => Subtype.val (Slot.scale F ℓ)
local notation "E" => Space F (r/2) r {0}
local notation "Map" => ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ

def image (Q : ι → ↥V → E) : Submodule ℝ (ι → ℝ) where
  carrier := {f | ∃ O : Map, Pass ℓ θ hA hs o O ∧ ∀ i, O (Q i) = f i}
  zero_mem' := ⟨0,fun _ _ _ _ _ => rfl,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨P,hP,hf⟩ ⟨R,hR,hg⟩
    refine ⟨P+R,?_,fun i => congrArg₂ (· + ·) (hf i) (hg i)⟩
    exact fun a b e y x => congrArg₂ (· + ·) (hP a b e y x) (hR a b e y x)
  smul_mem' := by
    rintro c f ⟨P,hP,hf⟩
    refine ⟨c • P,?_,fun i => congrArg (c • ·) (hf i)⟩
    exact fun a b e y x => congrArg (c • ·) (hP a b e y x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
