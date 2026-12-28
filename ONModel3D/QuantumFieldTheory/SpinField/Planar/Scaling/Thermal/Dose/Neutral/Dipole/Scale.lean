module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Configuration

/-! Exact dilation from radius one half and a scalar norm
test for projecting onto a low magnetic energy. -/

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
variable {v w : Point 2} {U : Tensor}

variable {d e : ℝ} {x : Magnetic K Δ}

theorem scale_shot (h : Geometry K Δ) (hv : radius v = 1) (ht : 0 < t) (ht' : t < 1/2) :
    flow (magneticExtension K) Δ (2*t) (shot K Δ (1/2) v) = shot K Δ t v := by
  have hg := antipodal hv (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hu : UnitRadius (2*t) := ⟨by positivity,by linarith only [ht']⟩
  have ha (j : Fin 2) :
      flow (magneticExtension K) Δ (2*t)
        (state (magneticExtension K) Δ ![j,j] ![(1/2:ℝ) • v,-((1/2:ℝ) • v)]) =
      (2*t)^(2*Δ) • state (magneticExtension K) Δ ![j,j] ![t • v,-(t • v)] := by
    rw [flow_state h.conformal h.bounded hu _ hg,energy_eq _ _ hu.1,
      show ((Nat.succ 1):ℝ) = 2 by norm_num]
    have hp : (2*t) • (![(1/2:ℝ) • v,-((1/2:ℝ) • v)] : Config 2 2) = ![t • v,-(t • v)] := by
      funext k
      fin_cases k <;> simp [smul_smul,show 2*t*2⁻¹ = t by ring]
    rw [hp]
  rw [shot,shot,pairAt,pairAt,map_sub,flow_vacuum h hu,traceAt,traceAt,
    radius_antipodal,radius_smul (by norm_num : (0:ℝ) ≤ 1/2),radius_antipodal,
    radius_smul ht.le,hv,mul_one,mul_one,show (2:ℝ)*(1/2) = 1 by norm_num,Real.one_rpow,
    map_smul,map_sum]
  simp only [ha,← Finset.smul_sum,smul_smul,div_mul_eq_mul_div,one_mul]

theorem eigen_shot (h : Geometry K Δ) (hx : Eigen (magneticExtension K) Δ d x)
    (hv : radius v = 1) (ht : 0 < t) (ht' : t < 1/2) :
    ⟪x,shot K Δ t v⟫_ℝ = (2*t)^d * ⟪x,shot K Δ (1/2) v⟫_ℝ := by
  have hu : UnitRadius (2*t) := ⟨by positivity,by linarith only [ht']⟩
  rw [← scale_shot h hv ht ht',← flow_symm h.conformal h.bounded hu,hx _ hu,
    real_inner_smul_left]

theorem read_zero {f : ℝ → Magnetic K Δ} {a c : ℝ} (hd : d ≤ e)
    (ht : Tendsto (fun t => ‖f t‖ / t^e) (𝓝[>] 0) (𝓝 a)) (ha : d = e → a = 0)
    (hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪x,f t⟫_ℝ = (2*t)^d * c) : c = 0 := by
  have hl := (Real.continuousAt_rpow_const 0 (e-d) (.inr (sub_nonneg.mpr hd))).tendsto
  have hs := (ht.mul (hl.mono_left nhdsWithin_le_nhds)).const_mul (‖x‖ / (2:ℝ)^d)
  have he : a * (0:ℝ)^(e-d) = 0 := by
    rcases hd.eq_or_lt with hp|hp
    · rw [ha hp,zero_mul]
    rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero]
  rw [he,mul_zero] at hs
  refine abs_nonpos_iff.mp (ge_of_tendsto hs ?_)
  filter_upwards [self_mem_nhdsWithin,hh] with t h₁ h₂
  change 0 < t at h₁
  have hu := abs_real_inner_le_norm x (f t)
  rw [h₂,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 2*t) d),
    Real.mul_rpow zero_le_two h₁.le] at hu
  rw [Real.rpow_sub h₁]
  field_simp
  rw [mul_assoc |c|,mul_comm |c|]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
