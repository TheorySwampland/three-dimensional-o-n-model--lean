module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Approx
import Mathlib.Tactic.FieldSimp

/-! Use the wall test only for a normalized bounded report.
The discarded part costs one ordinary high moment under the
full thermal law, without a change of volume or temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Infrared.Panel.White
open Tower (Cost First Local)
open Tower.Scale (decay decay_ratio)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A : Cost} {r R n : ℕ} {p q K : ℝ}

open Contact (project project_continuous)

def cut (M : ℝ) (W : Ω → ℝ) : Ω → ℝ := fun σ => Plate.Lattice.clip M W σ / M

theorem cutoff (ht : Current.BoundedTwist) (hK : 1 ≤ K) {δ : ℝ} (hd : 0 < δ)
    (hd' : δ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {b : Length.Band} {W : Ω → ℝ} {r R p : ℕ} {M A : ℝ},
      1 ≤ r → 4*r ≤ R → Continuous W → DependsOn W (box r : Set Site) →
      1 ≤ p → 0 < M → lpNorm W (2*p : ℕ) (XY.freeState b).toMeasure ≤ A →
      Wall b (cut M W) (3+7*δ) K r R →
      lpNorm (project b (box R) W) 2 (XY.freeState b).toMeasure ≤
        M * (B * ((r:ℝ)/R)^(3+δ)) + A ^ p / M ^ (p-1) := by
  obtain ⟨B,hB,h⟩ := bound ht hK hd hd'
  refine ⟨B,hB,?_⟩
  intro b W r R p M A hr hR hw hs hp hM hA hv
  let μ := (XY.freeState b).toMeasure
  have hc := Plate.Lattice.continuous_clip M hw
  have hu : Continuous (cut M W) := hc.div_const M
  have hdep : DependsOn (cut M W) (box r : Set Site) := fun _ _ he =>
    congrArg (fun x => max (-M) (min M x) / M) (hs he)
  have hunit (σ : Ω) : |cut M W σ| ≤ 1 := by
    rw [cut,abs_div,abs_of_pos hM,div_le_one hM]
    exact Plate.Lattice.abs_clip_le hM.le _ _
  have hh := h hr hR hu hdep hunit hv
  rw [← Design.square_eq (project_continuous _ _ hu)] at hh
  have h₂ := (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp hh
  have hi : MemLp (project b (box R) (Plate.Lattice.clip M W)) 2 μ :=
    (project_continuous _ _ hc).memLp_of_hasCompactSupport (.of_compactSpace _)
  refine (lpNorm_le_lpNorm_add_lpNorm_sub' hi (by norm_num)).trans (add_le_add ?_ ?_)
  · have he : project b (box R) (Plate.Lattice.clip M W) = M • project b (box R) (cut M W) := by
      funext σ
      simp only [Pi.smul_apply,smul_eq_mul,project,cut,integral_div,mul_div_cancel₀ _ hM.ne']
    rw [he,lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
      Real.norm_eq_abs,abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left h₂ hM.le
  rw [← project_sub _ _ hw hc]
  exact (project_two b _ (hw.sub hc)).trans (clip_error hw hp hM hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer
end
