module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Detect

/-! The sign of the first scalar is fixed by the magnetic pair.
An exact backward orbit through this unit vector keeps its direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField QFTInfra.Foundation QFTInfra.CFT
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (UnitRadius Backward Eigen Band)
open Dose.Leg (Magnetic Geometry)
open Dose.Neutral.Dipole (base)
open Infrared.Channel (ground)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e ρ t : ℝ} {x : Magnetic K Δ}

/-- Unit norm, with the sign measured on the base dipole. -/
def epsilon (g : Geometry K Δ) (e : ℝ) : Magnetic K Δ :=
  ‖ground g e‖⁻¹ • ground g e

theorem visible {μ : Crossing.Spectrum} {r : Bond.Radial Q Δ μ}
    {y : Magnetic r.K Δ} (hy : Primary.Visible r e y) (g : Geometry r.K Δ) :
    epsilon g e = ‖y‖⁻¹ • y := by
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) e
  rw [epsilon,hy.ground g,norm_smul_of_nonneg (inv_pos.mpr hp).le,smul_smul,
    mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]

theorem epsilon_eigen (g : Geometry K Δ) (he : 0 < e)
    (hf : Infrared.Channel.Floor K Δ e) :
    Eigen (magneticExtension K) Δ e (epsilon g e) := by
  intro t ht
  rw [epsilon,map_smul,Infrared.Channel.ground_eigen g he hf t ht,smul_comm]

theorem eq_epsilon (g : Geometry K Δ) (he : 0 < e)
    (hf : Infrared.Channel.Floor K Δ e) (hz : ground g e ≠ 0)
    (hx : Eigen (magneticExtension K) Δ e x) (hn : ‖x‖ = 1)
    (hb : ⟪x,base K Δ⟫_ℝ = (1/2:ℝ)^e * ‖ground g e‖) :
    x = epsilon g e := by
  have hp := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/2) e
  have hf' := Infrared.Wedge.ground_read (h := g) hx.band hf he
  have hpair := mul_left_cancel₀ hp.ne' (hf'.symm.trans hb)
  have heps : ‖epsilon g e‖ = 1 := norm_smul_inv_norm hz
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x (epsilon g e),
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hn,heps,epsilon,
    real_inner_smul_right,hpair,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  norm_num

theorem inverse_power (g : Geometry K Δ)
    {Z : ℝ → Magnetic K Δ} (hZ : Backward (magneticExtension K) Δ ρ Z)
    (he : Eigen (magneticExtension K) Δ e (Z 1)) (ht : UnitRadius t) :
    Z t = t^(-e) • Z 1 := by
  have hh : Backward (magneticExtension K) Δ e (fun b => b^(-e) • Z 1) := by
    refine ⟨?_,‖Z 1‖,?_⟩
    · intro a b ha hb
      rw [map_smul,he a ha,smul_smul,Real.mul_rpow ha.1.le hb.1.le,Real.rpow_neg ha.1.le,
        mul_comm,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ha.1 _).ne']
    · intro b hb
      rw [norm_smul_of_nonneg (Real.rpow_nonneg hb.1.le _),mul_comm]
  simpa only [one_smul] using hZ.proportional hh g.conformal g.bounded (a := 1)
    (by simp only [Real.one_rpow,one_smul]) ht

theorem energy_le (g : Geometry K Δ) (hn : ‖x‖ = 1)
    (he : Eigen (magneticExtension K) Δ e x)
    (hb : x ∈ Band (magneticExtension K) Δ ρ) : e ≤ ρ := by
  obtain ⟨Z,hZ,rfl⟩ := hb
  have ht : UnitRadius (1/2) := ⟨by norm_num,by norm_num⟩
  have hh := hZ.sharp g.conformal g.bounded ht
  rw [inverse_power g hZ he ht,norm_smul_of_nonneg (Real.rpow_nonneg ht.1.le _),
    hn,mul_one,one_mul] at hh
  exact le_of_not_gt fun h =>
    hh.not_gt (Real.rpow_lt_rpow_of_exponent_gt ht.1 (by norm_num) (neg_lt_neg h))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
