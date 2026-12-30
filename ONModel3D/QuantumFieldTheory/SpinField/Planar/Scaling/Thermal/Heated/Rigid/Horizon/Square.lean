module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Orbit

/-! Spectral decay is paid on both sides of the plane. No factor
depending on the length or separation of the words occurs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}


open Plane (innerWord innerWord_vector entry_scale at_four)
open Stress.Multiple.Expansion (orthogonal_decay)

variable {ι : Type} [Fintype ι] {w : ι → Word} {c : ι → ℝ}

theorem mirror_contraction (g : Geometry K Δ) (hh : 4 ≤ h) (w : ι → Word) (c : ι → ℝ) :
    |reflect K w c h| ≤ ‖flow (magneticExtension K) Δ (4/h)
      (combine w c (vector (magneticExtension K) Δ))‖^2 := by
  have hp : 0 < h := by linarith only [hh]
  let t := 4/h
  have ht : UnitRadius t := ⟨by unfold t; positivity,(div_le_one hp).mpr hh⟩
  let a := innerWord ht ∘ w
  let b := fun i => c i * energy Δ (w i).length t
  have he : reflect K a b 4 = reflect K w c h := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold a b
    rw [mul_mul_mul_comm,mul_assoc,Function.comp_apply,Function.comp_apply,
      entry_scale g (by linarith only [hh] : 2 ≤ h) ht (div_mul_cancel₀ _ hp.ne')]
  have hf : combine a b (vector (magneticExtension K) Δ) =
      flow (magneticExtension K) Δ t (combine w c (vector (magneticExtension K) Δ)) := by
    simp only [combine,map_sum,map_smul,a,b,Function.comp_apply,mul_smul,innerWord_vector g ht]
  rw [← he,← hf]
  exact at_four g a b

theorem mirror_decay (g : Geometry K Δ) (hd : 0 ≤ d) (hh : 4 ≤ h)
    (hx : combine w c (vector (magneticExtension K) Δ) ∈
      (Band (magneticExtension K) Δ d)ᗮ) :
    h^d * Real.sqrt (reflect K w c h) ≤ 4^d * ‖combine w c (vector (magneticExtension K) Δ)‖ := by
  have hp : 0 < h := by linarith only [hh]
  have ht : UnitRadius (4/h) := ⟨by positivity,(div_le_one hp).mpr hh⟩
  have h₁ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
    (le_abs_self _).trans (mirror_contraction g hh w c)⟩
  have h₂ := orthogonal_decay g.conformal g.bounded hd ht hx
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [← mul_assoc,← Real.mul_rpow hp.le ht.1.le,mul_div_cancel₀ _ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
