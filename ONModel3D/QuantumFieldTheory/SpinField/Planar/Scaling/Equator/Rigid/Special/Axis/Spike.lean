module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Drift
import Mathlib.Tactic.Linarith

/-! The possible pole of the upper-edge parametrization costs an
arbitrarily small amount in the integrated strip inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter MeasureTheory Set Strip
open scoped Topology

theorem spike {c B ε : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ P : ℝ → ℝ, Continuous P ∧ 0 ≤ P ∧ P 0 = 0 ∧ P 1 = 0 ∧
      (∫ r in Ioo (0:ℝ) 1, P r) ≤ ε ∧ ∀ r, |r-c| ≤ δ → B ≤ P r := by
  let d := min (min (c/2) ((1-c)/2)) (ε/(4*(B+1)))
  have hd : 0 < d :=
    lt_min (lt_min (half_pos hc.1) (half_pos (sub_pos.mpr hc.2))) (by positivity)
  obtain ⟨⟨hl,hu⟩,hb⟩ : (d ≤ c/2 ∧ d ≤ (1-c)/2) ∧ d ≤ ε / (4*(B+1)) :=
    ⟨le_min_iff.mp (min_le_left _ _),min_le_right _ _⟩
  let p : ContDiffBump c := ⟨d,2*d,hd,by linarith⟩
  let P := fun x => B * p x
  have hp : Continuous P := continuous_const.mul p.continuous
  have hz (r : ℝ) (hr : r ∉ Ioo (c-2*d) (c+2*d)) : P r = 0 := by
    have he' : 2*d ≤ dist r c := by
      rw [Real.dist_eq,← not_lt,abs_lt]
      exact fun h => hr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    exact mul_eq_zero_of_right B (p.zero_of_le_dist he')
  have hz' (r : ℝ) (hr : r ∉ Ioo (0:ℝ) 1) : P r = 0 :=
    hz r (fun h => hr ⟨by linarith only [h.1,hl],by linarith only [h.2,hu]⟩)
  refine ⟨d,hd,P,hp,fun r => mul_nonneg hB p.nonneg,hz' 0 (by simp),hz' 1 (by simp),?_,?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz',
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (setIntegral_mono_on (hp.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (C := B) measure_Ioo_lt_top.ne) measurableSet_Ioo
      (fun _ _ => mul_le_of_le_one_right hB p.le_one)).trans ?_
    rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (by linarith only [hd]),smul_eq_mul]
    linarith only [hd,(le_div_iff₀ (by positivity : 0 < 4 * (B+1))).mp hb]
  intro r hr
  have hx : r ∈ Metric.closedBall c p.rIn := by rwa [Metric.mem_closedBall,Real.dist_eq]
  exact le_of_eq (by rw [show P r = B * p r from rfl,p.one_of_mem_closedBall hx,mul_one])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
