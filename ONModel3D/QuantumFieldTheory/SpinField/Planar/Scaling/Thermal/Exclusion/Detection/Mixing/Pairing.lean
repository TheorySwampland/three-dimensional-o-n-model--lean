module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Spectrum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle

/-! Recover every one-mirror subtraction limit from just the three
joint pairings of the subreading and the original source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Selection.Threshold
open Stress.Fixed.Shell (mirror)
open Wall (Observable vacuum)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace

def reflection (X Y : Observable) (h : ℕ) : ℝ :=
  ∫ σ, X σ * Y (σ ∘ axisReflection 2 (2*h)) ∂vacuum

theorem mirror_sub (X W : Observable) (h : ℕ) (c : ℝ) :
    mirror (XY.freeState betaChi) (W - c • X) h =
      Real.sqrt (reflection X X h * ((-c) * (-c)) +
        (reflection X W h + reflection X W h) * (-c) + reflection W W h) := by
  have hi (F : Observable) : MemLp F 2 vacuum :=
    MemLp.of_bound F.continuous.aestronglyMeasurable ‖F‖ (.of_forall F.norm_coe_le_norm)
  have he : reflection X W h = reflection W X h :=
    Stress.Fixed.Shell.flip_swap free_at_chi _ _
      (.of_continuous X.continuous) (.of_continuous W.continuous)
  have hf : ⇑W - c • ⇑X = (-c) • ⇑X + ⇑W := by
    funext σ
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [mirror,hf]
  apply congrArg Real.sqrt
  refine (Stress.Fixed.Shell.pair_expand free_at_chi (hi X) (hi W) h (-c)).trans ?_
  change reflection X X h * ((-c)*(-c)) +
    (reflection X W h + reflection W X h) * (-c) + reflection W W h = _
  rw [he]

variable {ι : Type*} {l : Filter ι} {X W : ι → Observable} {r : ι → ℕ}
    {P : Fiber} {x w : P.E}

structure Pairing (P : Fiber) (l : Filter ι) (X W : ι → Observable) (r : ι → ℕ)
    (x w : P.E) : Prop where
  source : Tendsto (fun i => reflection (X i) (X i) (r i)) l (𝓝 ⟪x,x⟫_ℝ)
  joint : Tendsto (fun i => reflection (X i) (W i) (r i)) l (𝓝 ⟪x,w⟫_ℝ)
  piece : Tendsto (fun i => reflection (W i) (W i) (r i)) l (𝓝 ⟪w,w⟫_ℝ)

theorem Pairing.limit (h : Pairing P l X W r x w) (c : ℝ) :
    Tendsto (fun i => mirror (XY.freeState betaChi) (W i - c • X i) (r i)) l
      (𝓝 ‖w - c • x‖) := by
  simp_rw [mirror_sub]
  have he : ‖w - c • x‖ = Real.sqrt (⟪x,x⟫_ℝ * ((-c)*(-c)) +
      (⟪x,w⟫_ℝ + ⟪x,w⟫_ℝ) * (-c) + ⟪w,w⟫_ℝ) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq]
    apply congrArg Real.sqrt
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm x w]
    ring
  rw [he]
  exact (((h.source.mul_const _).add ((h.joint.add h.joint).mul_const _)).add h.piece).sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
