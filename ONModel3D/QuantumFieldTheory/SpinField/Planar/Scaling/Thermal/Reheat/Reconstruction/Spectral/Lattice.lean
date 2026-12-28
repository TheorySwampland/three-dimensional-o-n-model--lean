module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.RatioTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Parity

/-! A raw four-site observable in radial order. The common denominator
uses the dot-product pairs of the inner and outer points. It cancels
the entire external power, including the change from the spin unit to
the real component unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Crossing.Mobius
open Crossing (pattern polarization)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {Δ : ℝ} {ξ : ℂ}

def points (ξ : ℂ) : Config 2 4 := point ∘ frame ξ

def signs (s : Fin 4 → Bool) (i : Fin 4) : ℝ := if s i then 1 else -1

def denominator (β : ℝ) (A : Spacing) (ξ : ℂ) : ℝ :=
  latticePair β A (points ξ 0) (points ξ 1) * latticePair β A (points ξ 2) (points ξ 3)

def sample (s : Fin 4 → Bool) (ξ : ℂ) (β : ℝ) (A : Spacing) : ℝ :=
  cellCharge β A s (points ξ) / denominator β A ξ

theorem injective (hξ : Interior ξ) : Function.Injective (points ξ) :=
  point_injective.comp hξ.frame_injective

private theorem pair (Δ : ℝ) (x y : ℂ) :
    powerKernel Δ (point x) (point y) = ‖x-y‖ ^ (-2*Δ) := by
  have h : point x - point y = point (x-y) :=
    sub_eq_iff_eq_add.mpr (by rw [← point_add, sub_add_cancel])
  rw [powerKernel,h,point_radius]

private theorem radial_factor (Δ : ℝ) (ξ : ℂ) :
    powerKernel Δ (points ξ 0) (points ξ 1) * powerKernel Δ (points ξ 2) (points ξ 3) =
      ((4 * ‖ξ‖) ^ (2*Δ))⁻¹ := by
  simp only [points,Function.comp_apply,pair]
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  change paired (frame ξ) ^ (-2*Δ) = _
  rw [paired_frame,neg_mul,Real.rpow_neg (by positivity)]

private theorem denominator_limit (h : Realization S b a z P)
    (hS : IsRawField S) (hs : Scales P Δ) (hξ : Interior ξ) :
    Tendsto (fun j => (z j).val ^ 4 * denominator (b j) (a j) ξ)
      atTop (𝓝 (((4 * ‖ξ‖) ^ (2*Δ))⁻¹)) := by
  rw [← radial_factor]
  refine ((pair_limit h hS hs ((injective hξ).ne (by decide : (0:Fin 4) ≠ 1))).mul
    (pair_limit h hS hs ((injective hξ).ne (by decide : (2:Fin 4) ≠ 3)))).congr fun j => ?_
  rw [denominator,mul_mul_mul_comm,← pow_add]

private theorem polarize (s : Fin 4 → Bool) (l : Fin 4 → Fin 2) :
    polarization (signs s) l = Heat.Sign.coefficient s l / 4 := by
  have he (i : Fin 4) : (if l i = 0 then (1:ℂ) else (signs s i : ℂ) * Complex.I) =
      Heat.Sign.phase (s i) (l i) := by
    by_cases hu : s i = true <;> simp [Heat.Sign.phase,signs,hu]
  simp only [polarization,he,Heat.Sign.coefficient]

private theorem numerator_limit (h : Realization S b a z P) (hS : IsRawField S)
    (s : Fin 4 → Bool) (hξ : Interior ξ) :
    Tendsto (fun j => (z j).val ^ 4 * cellCharge (b j) (a j) s (points ξ))
      atTop (𝓝 (∑ l, polarization (signs s) l * componentKernel P 4 l (points ξ))) := by
  have hv := Equator.Magnetic.rounded_limit h.fine (tendsto_const_nhds (x := points ξ))
  refine (tendsto_finsetSum _ fun l _ =>
    (h.moving_component hS l (injective hξ) hv).const_mul
      (polarization (signs s) l)).congr fun j => ?_
  rw [cellCharge,Heat.Sign.read_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have ht : Real.sqrt 2 ^ 4 = 4 := by
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt zero_le_two]
    norm_num
  rw [polarize,mul_pow,ht]
  ring

theorem sample_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (s : Fin 4 → Bool) (hξ : Interior ξ) :
    Tendsto (fun j => sample s ξ (b j) (a j))
      atTop (𝓝 (pattern (componentKernel P 4) Δ (signs s) ξ)) := by
  have hd : ((4 * ‖ξ‖) ^ (2*Δ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.rpow_pos_of_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hξ.1)) _).ne'
  have ht := (numerator_limit h hS s hξ).div (denominator_limit h hS hs hξ) hd
  rw [div_inv_eq_mul,mul_comm _ ((4 * ‖ξ‖) ^ (2*Δ))] at ht
  exact ht.congr fun j => mul_div_mul_left _ _ (pow_ne_zero 4 (z j).property.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
