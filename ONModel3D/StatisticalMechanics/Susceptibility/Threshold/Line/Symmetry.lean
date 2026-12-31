module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Test
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Local
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar.Result
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Rotate the local reading before applying the scalar estimate.
Only the far observable must itself be scalar. The normalization
is a free-box moment of the original, uncentered reading. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter PhaseDiagram QuantumFieldTheory.SpinField Synchronous
open Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Direction (moment)
open Detect (freeCube)
open scoped ENNReal

variable {N : ℕ → ℕ} {s : Rate} {i n : ℕ} {C : ℝ} {V Y : Reading}

theorem represent (h : Moment.Control betaChi n C) (hc : s.M = 2*C)
    (hn : n ≤ 2^s.t*N i) (hV : DependsOn V (box (2^s.t*N i) : Set Site))
    (hY : Unit.Scalar Y) :
    Represents (XY.freeState betaChi) (test (XY.freeState betaChi) N s i) [] 1 V Y
      (moment (freeCube betaChi (2^s.t*N i)) (128:ℕ) V) := by
  let μ := XY.freeState betaChi
  refine ⟨Haar.average V,Haar.cov_eq (XY.freeState_isotropic
    NonGaussian.Threshold.betaChi_pos.le) V hY,?_⟩
  intro W hw a ha
  cases hw
  have ha' := lt_of_le_of_lt ENNReal.toReal_nonneg ha
  obtain ⟨h₁,h₂⟩ := Haar.center_bound h hn (by decide : 2 ≤ 128) hV
  have he := mul_le_mul_of_nonneg_left ha.le s.bound.le
  rw [hc, mul_comm _ a] at he
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha'),inv_mul_le_iff₀ ha',hc]
    exact h₁.trans he
  refine ⟨a⁻¹ • center μ (Haar.average V), ?_, ?_⟩
  · rw [map_smul]
    rfl
  constructor
  · intro U σ
    simp only [center,ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      Haar.scalar V U]
  · change E μ _ = 0
    simp only [center,map_smul,map_sub,E_one,smul_eq_mul,mul_one,sub_self,mul_zero]
  · intro σ τ hστ
    simp only [center,ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      Haar.depends hV hστ]
  · rw [Haar.high_smul _ (by decide),abs_of_pos (inv_pos.mpr ha'),inv_mul_le_iff₀ ha',hc]
    exact h₂.trans he

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
