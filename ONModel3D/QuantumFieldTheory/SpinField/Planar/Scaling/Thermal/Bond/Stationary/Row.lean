module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial

/-! A critical realization in the unit of the full spin. The multiplier
is read once from the limiting axis, and all four-site measurements
can then be made on the original integer sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Rigid (line normalizedLaw normalizedKernel)
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {Q : FieldLaw 2} {Δ : ℝ}

def endpoint : Length.Band := ⟨betaChi,(half_lt_self betaChi_pos).le,le_rfl⟩

def factor (Q : FieldLaw 2) : ℝ := (Real.sqrt (2 * line Q 1))⁻¹

def spinLaw (Q : FieldLaw 2) : FieldLaw 2 := Q.map (fun ω => factor Q • ω)

theorem factor_pos (hu : 0 < line Q 1) : 0 < factor Q := by
  unfold factor
  positivity

theorem component (Q : FieldLaw 2) :
    (spinLaw Q).map (fun ω => Real.sqrt 2 • ω) = normalizedLaw Q := by
  rw [spinLaw,map_smul_map_smul,factor,Real.sqrt_mul zero_le_two,mul_inv,
    ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rfl

theorem kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1) :
    Reheat.componentKernel (spinLaw Q) = normalizedKernel Q := by
  obtain ⟨M,_,hr,hk⟩ := Equator.Rigid.normalized_reconstruction hν hS hp hQ hu
  rw [Reheat.componentKernel,component]
  funext m l x
  by_cases hx : Function.Injective x
  · exact Equator.Magnetic.kernel_eq hr.1 hk l hx
  simp only [normalizedKernel,Equator.Magnetic.kernel,ite_eq_right hx,mul_zero]

theorem spin_scales (hu : 0 < line Q 1) (hs : Scales Q Δ) : Scales (spinLaw Q) Δ :=
  Collision.scales_adjust hs ⟨_,factor_pos hu⟩

theorem row (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hu : 0 < line Q 1) :
    Reheat.Realization S (fun _ => endpoint) (fun i => reciprocal (u i) (h.pos i))
      (fun i => Collision.adjust ⟨factor Q,factor_pos hu⟩ (probeUnit ν S p)
        (reciprocal (u i) (h.pos i))) (spinLaw Q) := by
  have he : XY.freeState endpoint = ν := (free_unique hν (XY.freeState_free betaChi_pos.le)).symm
  refine ⟨vanishing_reciprocal h.strict h.pos,?_,?_,?_⟩
  · simp only [endpoint,m_betaChi,mul_zero]
    exact tendsto_const_nhds
  · have hd : Tendsto (fun j => (u j : ℝ) / u j) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun j => (div_self (Nat.cast_pos.mpr (h.pos j)).ne').symm
    have ht := (Equator.Rigid.tendsto_axial hν hS hp h.pos h.strict.tendsto_atTop
      h.limit.1 one_pos hd).const_mul (factor Q ^ 2)
    have hf : factor Q ^ 2 * (2 * line Q 1) = 1 := by
      rw [factor,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
    rw [hf] at ht
    refine ht.congr fun i => ?_
    rw [he,reciprocal,meshRadius_reciprocal _ (h.pos i),Collision.adjust,mul_pow,mul_assoc]
    rfl
  · have hl := fieldLimit_map_smul h.limit (tendsto_const_nhds (x := factor Q))
    simp only [he,spinLaw]
    convert hl using 1
    funext i
    rw [law_change ν hS (probeUnit ν S p)]
    simp only [Collision.adjust,mul_div_cancel_right₀ _ (probeUnit ν S p _).property.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary
end
