module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Outside

/-! When a finite sum has zero projection on the indicated energy
band, its planar mirror pairing decays with the terminal exponent
of the band. The cost may depend on the whole sum. -/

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

open Stress.Multiple.Expansion (orthogonal_decay)
open Stress.Insertion.Wick (count)

variable {ι : Type} [Fintype ι] {w : ι → Word} {c : ι → ℝ}

def reflect (K : Kernel 2) (w : ι → Word) (c : ι → ℝ) (h : ℝ) :=
  ∑ i, ∑ j, c i * c j * entry K h (w i) (w j)

theorem reflect_eq (r : Bond.Radial Q Δ μ) (g : Geometry r.K Δ) (hh : 2 ≤ h)
    (w : ι → Word) (c : ι → ℝ) :
    reflect r.K w c h =
      ⟪flow (magneticExtension r.K) Δ (2/h)
          (combine w c (vector (magneticExtension r.K) Δ)),
        combine w c (outside r.K Δ h)⟫_ℝ := by
  simp only [reflect,combine,map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,outside_pair r g hh,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem reflect_decay (r : Bond.Radial Q Δ μ) (g : Geometry r.K Δ)
    (hw : WordBound Q) (hd : 0 ≤ d)
    (hx : combine w c (vector (magneticExtension r.K) Δ) ∈
      (Band (magneticExtension r.K) Δ d)ᗮ) :
    ∃ C : ℝ, ∀ h : ℝ, 2 ≤ h → h^d * |reflect r.K w c h| ≤ C := by
  let x := combine w c (vector (magneticExtension r.K) Δ)
  let C := ∑ i, ‖c i‖ * (count (w i).length * cost Δ (w i))
  refine ⟨2^d * ‖x‖ * C,fun h hh => ?_⟩
  have hp : 0 < h := zero_lt_two.trans_le hh
  let y := combine w c (outside r.K Δ h)
  have hy : ‖y‖ ≤ C := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (outside_norm r g hw hh _) (norm_nonneg _)
  rw [reflect_eq r g hh]
  have ht := orthogonal_decay g.conformal g.bounded hd (scale_unit hh) hx
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul ht hy (norm_nonneg _) ((norm_nonneg _).trans ht)))
      (Real.rpow_nonneg hp.le _)).trans_eq ?_
  change h^d * ((2/h)^d * ‖x‖ * C) = _
  rw [← mul_assoc,← mul_assoc,← Real.mul_rpow hp.le (by positivity),mul_div_cancel₀ _ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
