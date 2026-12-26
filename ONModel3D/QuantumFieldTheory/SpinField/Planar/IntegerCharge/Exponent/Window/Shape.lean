module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! Shrinking widths concentrate each test at the common center.
The radius before rescaling may depend on the test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Scaling Filter QFTInfra.Foundation
open scoped Topology

theorem localize_concentrates {f : Fin 2 → RealTest} {i : Fin 2}
    (hf : IsProbabilityTest (f i)) (x : Point 2) {u : ℕ → Spacing}
    (hu : Tendsto (fun j => (u j).val) atTop (𝓝 0)) :
    Collision.Concentrates (fun j => localize f x (u j) i) x := by
  obtain ⟨R, _, hb⟩ := hf.bump
  exact Collision.Split.concentrates_of_bumps (r := fun j => (u j).val * R)
    (by simpa only [zero_mul] using hu.mul_const R) (fun j => localize_bump hb x (u j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
