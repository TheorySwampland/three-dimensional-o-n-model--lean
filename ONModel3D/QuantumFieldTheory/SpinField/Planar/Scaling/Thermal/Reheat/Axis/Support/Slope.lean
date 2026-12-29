module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Maximum
import Mathlib.Tactic.Linarith

/-! Supporting slopes for the axial correlation of a thermal law. The
normalization is the two-point reading of that same law at the chosen
logarithmic dilation time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter Real
open Equator.Rigid (line)
open scoped Topology

variable {S : LatticeFamily} {B : FieldLaw 2} {η c C : ℝ}

theorem slope (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hB : B ∈ family S) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ s q : ℝ, |q| ≤ M ∧ ∀ u : ℝ,
        line (action s B) (exp u) ≤ line (action s B) 1 * exp (-q*u + ε*u^2) := by
  have h := strict (hg.orbit hη hc hC hS hB).strict
  obtain ⟨_,D,_,hD,hb⟩ := h.growth
  let f := fun s => log (line B (exp s))
  have hc' : Continuous (fun s => line B (exp s)) := by
    refine continuous_iff_seqContinuous.mpr fun x s hx => ?_
    have hr (r : ℝ) (hr : 0 < r) : profile B r / 2 = line B r := by
      rw [component B hr]
      ring
    have ht := hg.moving_profile hη hc hS (Y := fun _ => B) (fun _ => hB)
      tendsto_const_nhds (exp_pos s) (fun i => exp_pos (x i)) ((continuous_exp.tendsto s).comp hx)
    change Tendsto (fun i => line B (exp (x i))) atTop (𝓝 (line B (exp s)))
    simpa only [hr _ (exp_pos _)] using ht.div_const (2:ℝ)
  have hf : Continuous f := hc'.log fun s => (h.positive _ (exp_pos s)).ne'
  have hu : ∀ s, f s - f 0 ≤ |log D| + 2 * |s| := by
    intro s
    simp only [f,exp_zero]
    rcases le_total 0 s with hs | hs
    · have hle := (order hS hg hη hc hC hB one_pos (one_le_exp_iff.mpr hs)).2
      exact (sub_nonpos.mpr (log_le_log (h.positive _ (exp_pos s)) hle)).trans (by positivity)
    have hle := (hb _ 1 (exp_pos s) (exp_le_one_iff.mpr hs)).2
    have hl := log_le_log (h.positive _ (exp_pos s)) hle
    have ht := h.positive 1 one_pos
    rw [one_div,log_mul (by positivity) ht.ne',log_mul hD.ne' (by positivity),
      log_rpow (by positivity),log_inv,log_exp] at hl
    rw [abs_of_nonpos hs]
    linarith only [hl,le_abs_self (log D),hs,mul_nonpos_of_nonneg_of_nonpos h.gap.le hs]
  refine ⟨2 * (|log D|+3),fun ε he he' => ?_⟩
  obtain ⟨s,q,hq,hh⟩ := Equator.Rigid.Special.Axis.maximum hf (abs_nonneg _) hu he he'
  refine ⟨s,q,hq,fun u => ?_⟩
  have h₁ := exp_le_exp.mpr (hh u)
  rw [exp_sub,show f (s+u) = log (line B (exp (s+u))) from rfl,
    show f s = log (line B (exp s)) from rfl,exp_log (h.positive _ (exp_pos _)),
    exp_log (h.positive _ (exp_pos _))] at h₁
  have h₂ := (div_le_iff₀ (h.positive _ (exp_pos s))).mp h₁
  have h₃ := line_action hS hg hη hc hC hB s one_pos
  rw [mul_one] at h₃
  rw [exp_add,line_action hS hg hη hc hC hB s (exp_pos u),h₃,
    mul_left_comm (exp _),mul_comm (exp _) (line (action s B) 1)] at h₂
  exact le_of_mul_le_mul_left h₂ (positive hS hg hη hc hC hB s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
