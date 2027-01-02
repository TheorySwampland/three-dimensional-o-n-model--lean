module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! A homogeneous scalar reading is zero if its three first derivatives vanish and its degree is positive. A nontrivial rotation character also kills the degree-zero term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

variable {m : ℕ} {p : Point 2} {w : Point 2 → ℂ}

theorem directions {L : Point 2 →L[ℝ] ℂ}
    (hu : L (axis 0) + I * L (axis 1) = 0)
    (hd : L (axis 0) + I * L (-axis 1) = 0)
    (hp : L (axis 2) + I * L 0 = 0) (p : Point 2) : L p = 0 := by
  rw [map_neg,mul_neg] at hd
  have h₁ : L (axis 1) = 0 := by
    have h : I * L (axis 1) = 0 := by linear_combination (hu - hd) / 2
    exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  have hA (i : Fin 3) : L (axis i) = 0 := by
    fin_cases i
    · change L (axis 0) = 0
      simpa only [h₁,mul_zero,add_zero] using hu
    · exact h₁
    · change L (axis 2) = 0
      simpa only [map_zero,mul_zero,add_zero] using hp
  have he : p = ∑ i, p i • axis i := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  rw [he,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,hA,smul_zero]

theorem Weight.zero_degree (h : Weight 0 m w) (hp : radius p < 1) : w p = w 0 := by
  have ht : Tendsto (fun t : ℝ => t • p) (𝓝[>] 0) (𝓝 0) := by
    have hm : Continuous (fun t : ℝ => t • p) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hm.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hw := (h.smooth (by simp [radius] : radius (0:Point 2) < 1)).continuousAt.tendsto
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hw.comp ht)
  filter_upwards [Stress.Fusion.Odd.Layer.eventually_unit] with t ht
  rw [Function.comp_apply,h.scale ht hp,pow_zero,one_mul]

theorem Weight.zero_origin (h : Weight k (m+1) w) : w 0 = 0 := by
  have hp := ((phase_deriv 0).fun_pow (m+1)).mul_const (w 0)
  have he := hp.unique ((hasDerivAt_const (0:ℝ) (w 0)).congr_of_eventuallyEq (by
    refine Eventually.of_forall fun t => ?_
    simpa only [map_zero] using (h.turn t (by simp [radius] : radius (0:Point 2) < 1)).symm))
  rw [phase_zero,one_pow,mul_one,mul_one] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero
    (by exact_mod_cast Nat.succ_ne_zero m) (neg_ne_zero.mpr Complex.I_ne_zero))

theorem Weight.zero_of_step (h : Weight (k+1) m w) (hp : radius p < 1)
    (hu : ∀ z, radius z < 1 → step (axis 0) (axis 1) w z = 0)
    (hd : ∀ z, radius z < 1 → step (axis 0) (-axis 1) w z = 0)
    (hz : ∀ z, radius z < 1 → step (axis 2) 0 w z = 0) : w p = 0 := by
  let r := (1:ℝ)/2
  have hr : r ∈ Set.Ioo (0:ℝ) 1 := ⟨one_half_pos,one_half_lt_one⟩
  have hl := shrink (show UnitRadius r from ⟨hr.1,hr.2.le⟩) hp
  have h₁ := ((h.smooth hl).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).smul_const p)
  rw [one_smul,directions (hu _ hl) (hd _ hl) (hz _ hl)] at h₁
  have h₂ := ((hasDerivAt_id' r).ofReal_comp.fun_pow (k+1)).mul_const (w p)
  have he := h₂.unique (h₁.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact (h.scale ⟨ht.1,ht.2.le⟩ hp).symm))
  exact (mul_eq_zero.mp he).resolve_left (by
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    simp only [Complex.ofReal_one,mul_one]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (pow_ne_zero _ hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
