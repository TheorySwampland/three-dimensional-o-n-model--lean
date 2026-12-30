module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Power
import Mathlib.Tactic.Linarith

/-! The physical unit heat resolves the full space. Removing all levels
through a cutoff gives power decay with a strictly larger exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heated Heats unitRadial radial unit_mem)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H}
    {C J : Conjugation H} {K Z : H →L[ℂ] H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x : H} {d e r a : ℝ}

theorem levels_of_heated (h : Heated M D P C K Z) : Levels K := by
  have hs : K.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ
    rw [← K.adjoint_inner_right, h.adjoint]
  refine ⟨h.compact,hs,fun x => ?_⟩
  obtain ⟨f,hf,hx⟩ := h.resolve x
  have he (d) : part K d x = f d := by
    have hv : HasSum (fun i => part K d (f i)) (part K d x) := (part K d).hasSum hx
    refine (hv.unique (hasSum_single d (fun i hi => ?_))).trans (part_self (mem_layer.mpr (hf d)))
    exact part_other hs (mem_layer.mpr (hf i)) (Ne.symm hi)
  simpa only [he] using hx

local notation "T" => unitRadial J l p

omit [CompleteSpace H] in
theorem layer_power (hh : Heats J l p) (hx : x ∈ layer T d)
    (hr : r ∈ Ioc (0:ℝ) 1) : radial J l p r x = r^d • x :=
  hh.radial_power (e := d) ((mem_layer.mp hx).trans (Complex.coe_smul _ _)) hr

omit [CompleteSpace H] in
theorem layer_nonneg (hh : Heats J l p) (hx : x ∈ layer T d) (hne : x ≠ 0) : 0 ≤ d := by
  have hc : ‖T x‖ ≤ ‖x‖ := hh.radial_contract ⟨unit_mem.1,unit_mem.2.le⟩ x
  rw [mem_layer.mp hx,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hc
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp
    (le_of_mul_le_mul_right (hc.trans_eq (one_mul _).symm) (norm_pos_iff.mpr hne)))

theorem part_radial (hh : Heats J l p) (hs : Levels T)
    (hr : r ∈ Ioc (0:ℝ) 1) (d : ℝ) (x : H) :
    part T d (radial J l p r x) = r^d • part T d x := by
  have hv : HasSum (fun e => part T d (radial J l p r (part T e x)))
      (part T d (radial J l p r x)) := (part T d).hasSum ((radial J l p r).hasSum (hs.expansion x))
  refine (hv.unique (hasSum_single d (fun e he => ?_))).trans ?_
  · rw [layer_power hh (part_mem T e x) hr, ContinuousLinearMap.map_smul_of_tower,
      part_other hs.symmetric (part_mem T e x) (Ne.symm he), smul_zero]
  rw [layer_power hh (part_mem T d x) hr, ContinuousLinearMap.map_smul_of_tower,
    part_self (part_mem T d x)]

/-- A single gap works for all vectors with no low component. -/
theorem radial_decay (hh : Heats J l p) (hs : Levels T)
    (hgap : ∀ d > a, layer T d ≠ ⊥ → e ≤ d) (hz : ∀ d ≤ a, part T d x = 0)
    (hr : r ∈ Ioc (0:ℝ) 1) : ‖radial J l p r x‖ ≤ r^e * ‖x‖ := by
  let z (d : ℝ) := radial J l p r (part T d x)
  have hz' (d : ℝ) : z d ∈ layer T d := by
    rw [show z d = _ from layer_power hh (part_mem T d x) hr, ← Complex.coe_smul]
    exact (layer T d).smul_mem _ (part_mem T d x)
  have hle (d : ℝ) : ‖z d‖ ≤ r^e * ‖part T d x‖ := by
    rw [show z d = _ from layer_power hh (part_mem T d x) hr, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    by_cases h₀ : part T d x = 0
    · simp [h₀]
    have hd := hgap d (lt_of_not_ge fun h => h₀ (hz d h))
      ((Submodule.ne_bot_iff _).mpr ⟨_,part_mem T d x,h₀⟩)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hd) (norm_nonneg _)
  have hv := hs.expansion x
  have hu : HasSum z (radial J l p r x) := (radial J l p r).hasSum hv
  apply le_of_sq_le_sq _ (mul_nonneg (Real.rpow_nonneg hr.1.le _) (norm_nonneg _))
  refine le_of_tendsto_of_tendsto (hu.norm.pow 2) ((hv.norm.const_mul _).pow 2)
    (Eventually.of_forall fun F => ?_)
  change ‖∑ d ∈ F, z d‖^2 ≤ (r^e * ‖∑ d ∈ F, part T d x‖)^2
  rw [hs.pythagoras hz', mul_pow, hs.pythagoras (fun d => part_mem T d x), Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (hle d) 2).trans_eq (mul_pow _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
