module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Link

/-! Real translations on the reflected Hilbert space translate every
point of the magnetic probe with its labels and normalization intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical QFTInfra.Foundation
open Critical.Rotation (physical physical_real realOrbit cutLine cutLine_real)
open NonzeroQFT (coordinatePacketTransverse_physicalRealTranslation)

def move (p : Probe) (d : Point 2) (hd : 0 ≤ d 0) : Probe :=
  ⟨p.n, p.label, fun k => p.position k + d, p.positive.shift hd⟩

theorem physical_move {Q : FieldLaw 2} (B : Reflection Q) (p : Probe)
    (d : Point 2) (hd : 0 ≤ d 0) :
    physical (B.mirrors.axis 0) (fun j => (d j : ℂ)) (B.vector p) = B.vector (move p d hd) := by
  rw [physical_real _ B.mirrors d hd, realOrbit]
  simp only [Reflection.vector, map_smul]
  rw [B.charted.point_translate _ p.label p.positive _ (NNReal.coe_nonneg _)]
  simp only [Rotation.axis, coordinatePacketTransverse_physicalRealTranslation]
  rfl

def offset (j : Fin 3) (δ t : ℝ) : Point 2 :=
  (2*δ) • Rotation.axis 0 + t • Rotation.axis j

theorem offset_nonneg (j : Fin 3) {δ t : ℝ} (ht : |t| < δ) : 0 ≤ offset j δ t 0 := by
  have hδ : 0 < δ := (abs_nonneg t).trans_lt ht
  by_cases hj : j = 0
  · subst j
    simp only [offset, Pi.add_apply, Pi.smul_apply, Rotation.axis, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    linarith only [hδ, (abs_lt.mp ht).1]
  · simpa [offset, Rotation.axis, hj] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le)

theorem cut_move {Q : FieldLaw 2} (B : Reflection Q) (p : Probe) (j : Fin 3)
    {δ t : ℝ} (ht : |t| < δ) :
    physical (B.mirrors.axis 0) (cutLine 0 j δ t) (B.vector p) =
      B.vector (move p (offset j δ t) (offset_nonneg j ht)) := by
  rw [cutLine_real]
  exact physical_move B p (offset j δ t) (offset_nonneg j ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
