module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Signal

/-! Both sides of the thermal energy interval follow from
the radial dipole alone. No scalar sphere representative or
thermal lattice comparison is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
open Sphere.Power (Leading)
open NonGaussian.Pairing (WordBound)

variable {d : ℝ} {x : Magnetic K Δ}

open Bond.Singlet

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
    {y : Magnetic r.K Δ} (hp : Profile r.K Δ d y)
include h hp

theorem Profile.weight :
    Tendsto (fun t => Bond.Singlet.weight μ t / t^d) (𝓝[>] 0)
      (𝓝 ((4:ℝ)^d * ⟪base r.K Δ,y⟫_ℝ)) := by
  refine (hp.read r h).congr' ?_
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  rw [read_eq r ht.1 ht.2]

theorem Profile.threshold : ∀ᵐ x ∂μ .singlet, d ≤ x.1 := by
  let A := (4:ℝ)^d * ⟪base r.K Δ,y⟫_ℝ
  apply Crossing.threshold_of_power (C := A+1)
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one),
    (hp.weight r h).eventually_le_const (lt_add_one A)] with t ht ht'
  exact ⟨r.resolution.axis_integrable ht.1 ht.2 _,
    (div_le_iff₀ (Real.rpow_pos_of_pos ht.1 d)).mp ht'⟩

theorem Profile.interval (hw : WordBound Q) :
    2*Δ ≤ d ∧ d + 1/1000 < min (4*Δ) (11/4) := by
  refine ⟨?_,r.resolution.expansion.margin r.moments r.separated r.conformal
    (r.support hw).1 r.lower r.upper (hp.threshold r h)⟩
  by_contra! hlt
  let c := Bond.Singlet.weight μ (1/2) * 2^(2*Δ)
  have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr (sub_nonneg.mpr hlt.le))).tendsto.const_mul c
  rw [Real.zero_rpow (sub_pos.mpr hlt).ne',mul_zero] at ht
  refine (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) d)
    (Leading.positive hp)).not_ge
      (le_of_tendsto_of_tendsto (hp.weight r h) (ht.mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))]
    with t ht
  rw [Real.rpow_sub ht.1,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (r.return_bound hw ht.1 ht.2.le)
    (Real.rpow_pos_of_pos ht.1 d).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
