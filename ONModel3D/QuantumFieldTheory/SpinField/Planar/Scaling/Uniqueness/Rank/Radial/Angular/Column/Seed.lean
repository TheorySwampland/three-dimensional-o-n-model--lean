module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Endpoint.Seed

/-! Positivity at every neutral pair passes to the ground vector.
Centering removes a multiple of the already wedged vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Neutral.Dipole (vacuum traceAt unitAxis axis_unit antipodal)
open Double (wedge bundle bundle_apply)
open Thermal.Dose.Neutral.Fourier (Label)
open Thermal.Infrared
open Thermal.Infrared.Replica
open Thermal.Infrared.Correlation (tick tick_unit)

namespace Profile

theorem of_pair (p : Profile K Δ) (hu : Δ ≤ 3/4) {e : ℝ} (he : 0 < e)
    (hf : Channel.Floor K Δ e) {x : Magnetic K Δ} {s : ℝ}
    (hp : ∀ a : Label 0, p.Positive hu s x (a.read K Δ)) :
    p.Positive hu s x (Channel.ground p.geometry e) := by
  intro W κ hκ ht t
  let Ω := vacuum K Δ
  let T := p.insertion hu W hκ t
  have hz : bundle Ω Ω = 0 := by rw [bundle_apply,wedge,sub_self,smul_zero]
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hu' : (1/2:ℝ) < 1 := by norm_num
  have hl := Endpoint.limit p.geometry hf he hh hu'
  refine ge_of_tendsto ((tendsto_const_nhds (x := wedge Ω x)).inner (𝕜 := ℝ)
    ((T.continuous.tendsto _).comp (Double.wedge_limit (tendsto_const_nhds (x := Ω)) hl))) ?_
  refine Eventually.of_forall fun n => ?_
  let r := tick n * (1/2:ℝ)
  have hr : 0 < r := mul_pos (tick_unit n).1 hh
  have hr' : r < 1 := (mul_le_of_le_one_left hh.le (tick_unit n).2).trans_lt hu'
  let z := r • unitAxis
  let a : Label 0 := ⟨![z,-z],antipodal axis_unit hr hr',![true,false],by decide⟩
  have hq := hp a W hκ ht t
  have ha : traceAt K Δ z (-z) = (radius (z- -z)^(2*Δ)/2) • a.read K Δ := by
    rw [Thermal.Dose.Neutral.Fourier.Label.read,Thermal.Dose.Neutral.Fourier.two a.neutral]
    rfl
  change 0 ≤ ⟪wedge Ω x,T (bundle Ω ((r^e)⁻¹ • (traceAt K Δ z (-z) - Ω)))⟫_ℝ
  rw [ha,map_smul,map_sub,hz,sub_zero,map_smul,map_smul,map_smul,real_inner_smul_right,
    real_inner_smul_right,bundle_apply]
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr.le e))
    (mul_nonneg (div_nonneg (Real.rpow_nonneg (show 0 ≤ radius (z- -z) from Real.sqrt_nonneg _) _) zero_le_two) hq)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
