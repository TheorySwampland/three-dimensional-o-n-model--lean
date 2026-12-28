module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Trigonometric.Expansion

/-! On a narrow energy interval the upper endpoint power approximates
the heat flow in norm, with an error independent of the interval's location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial Filter MeasureTheory Matrix
open Trigonometric (Equivariant)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b t : ℝ}
    {W : Submodule ℝ (Space G Δ)} {F : Point 2 → Space G Δ}
    {x y : Space G Δ} {Q : Tensor}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc hb in
theorem form_lower (ht : UnitRadius t) (hx : x ∈ Band G Δ b) :
    t^b * ‖x‖^2 ≤ ⟪x,flow G Δ t x⟫_ℝ := by
  have he := band_lower hc hb hx ht.sqrt
  rw [Real.rpow_neg ht.sqrt.1.le,le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht.sqrt.1 _)] at he
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ht.sqrt.1.le _) (norm_nonneg _)) he 2
  rw [mul_pow,sq ((Real.sqrt t)^b),← Real.mul_rpow ht.sqrt.1.le ht.sqrt.1.le,
    Real.mul_self_sqrt ht.1.le,flow_norm_sq hc hb ht] at hh
  exact hh

include hc hb in
theorem norm_bound (ht : UnitRadius t) (ha : 0 ≤ a)
    (hx : x ∈ Band G Δ b) (hy : x ∈ (Band G Δ a)ᗮ) :
    ‖flow G Δ t x - t^b • x‖^2 ≤ ((t^a)^2-(t^b)^2) * ‖x‖^2 := by
  have he := form_lower hc hb ht hx
  have hl := Stress.Multiple.Expansion.orthogonal_decay hc hb ha ht hy
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,norm_smul_of_nonneg
    (Real.rpow_nonneg ht.1.le _)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2,
    mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht.1.le b)]

variable {δ ε : ℝ}

theorem width (ht : UnitRadius t) (ha : 0 ≤ a)
    (he : 1 - (t^δ)^2 ≤ ε^2) : (t^a)^2 - (t^(a+δ))^2 ≤ ε^2 := by
  have h := Real.rpow_le_one ht.1.le ht.2 ha
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg ht.1.le _) h 2
  rw [one_pow] at hh
  rw [Real.rpow_add ht.1,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (t^a)),
    mul_le_mul_of_nonneg_right hh (sq_nonneg ε)]

include hc hb in
theorem estimate (ht : UnitRadius t) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (he : 1 - (t^δ)^2 ≤ ε^2)
    (hx : x ∈ Band G Δ (a+δ)) (hy : x ∈ (Band G Δ a)ᗮ) :
    ‖flow G Δ t x - t^(a+δ) • x‖ ≤ ε * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hε (norm_nonneg _))
  rw [mul_pow]
  exact (norm_bound hc hb ht ha hx hy).trans
    (mul_le_mul_of_nonneg_right (width ht ha he) (sq_nonneg _))

theorem exists_width {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, UnitRadius (r i)) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ i ∈ s, 1 - ((r i)^δ)^2 ≤ ε^2 := by
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i ∈ s, 1 - ((r i)^d)^2 ≤ ε^2 := by
    refine (eventually_all_finset s).mpr fun i hi => ?_
    have hc' : ContinuousAt (fun d : ℝ => 1 - ((r i)^d)^2) 0 :=
      continuousAt_const.sub ((continuousAt_const.rpow continuousAt_id
        (Or.inl (hr i hi).1.ne')).pow _)
    exact hc'.continuousWithinAt.tendsto.eventually_le_const
      (by simpa using sq_pos_of_pos hε)
  exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and he).exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
end
