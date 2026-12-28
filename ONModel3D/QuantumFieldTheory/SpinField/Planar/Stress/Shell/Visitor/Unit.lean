module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Trial

/-!
# The wall estimate in the magnetic unit of the sampling mesh
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor


def physical (Δ B : ℝ) (z : Spacing → Spacing) (a : Spacing) (R : ℕ+) (A : Tensor) :
    Observable := fun σ => stress Δ B a (z a) R.val σ 0 A

def ratio (Δ : ℝ) (z : Spacing → Spacing) (a : Spacing) (R : ℕ+) : ℝ :=
  (Gap.spread a R).val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z a).val)^2

theorem ratio_pos (Δ : ℝ) (z : Spacing → Spacing) (a : Spacing) (R : ℕ+) :
    0 < ratio Δ z a R :=
  mul_pos (Real.rpow_pos_of_pos (Gap.spread a R).property _)
    (pow_pos (div_pos (z _).property (z a).property) _)

theorem physical_eq (Δ B : ℝ) (z : Spacing → Spacing) (a : Spacing) (R : ℕ+) (A : Tensor) :
    (-(a.val⁻¹)^3) • template Δ B z R A = ratio Δ z a R • physical Δ B z a R A := by
  let D : Calibration := ⟨fun _ => R, fun _ _ => 1, fun _ _ => 0, 0⟩
  have he := Expansion.growing_scale Δ B z D (Gap.spread a R) .diagonal R
  simp only [Gap.ratioMesh_spread, multiplier, splitRatio, D, mul_one, div_one] at he
  funext σ
  simp only [Pi.smul_apply, smul_eq_mul, template, physical, stress, ← mul_assoc]
  rw [templateScale, Gap.spread] at he
  unfold ratio Gap.spread
  dsimp only
  simp only [← mul_assoc] at he
  rw [he]

theorem unit_prediction (Δ B : ℝ) (z : Spacing → Spacing)
    (a : Spacing) (R : ℕ+) (A : Tensor) (k : ℕ) :
    ratio Δ z a R * ((a.val * k)^3 * prediction (physical Δ B z a R A) k) =
      (k : ℝ)^3 * prediction (template Δ B z R A) k := by
  have he := congrArg (fun X => prediction X k) (physical_eq Δ B z a R A)
  have ha : 0 < a.val := a.property
  rw [prediction_smul, prediction_smul, abs_neg, abs_of_pos (pow_pos (inv_pos.mpr ha) 3),
    abs_of_pos (ratio_pos ..)] at he
  calc
    _ = (a.val * k)^3 * (ratio Δ z a R * prediction (physical Δ B z a R A) k) := by ring
    _ = _ := by
      rw [← he]
      field_simp

theorem ratio_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {a : ℕ → Spacing} {R : ℕ → ℕ+} {t : ℝ} (hr : Tendsto R atTop atTop) (ht : 0 < t)
    (hu : Tendsto (fun j => (Gap.spread (a j) (R j)).val) atTop (𝓝 t)) :
    Tendsto (fun j => ratio Δ z (a j) (R j)) atTop (𝓝 1) := by
  simpa only [Gap.ratioMesh_spread] using! tendsto_splitMagnetic_moving hν hS h hr ht hu

end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
