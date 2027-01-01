module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every physical patch satisfies the hypotheses for the vector
diagonal estimate, with the same regularity constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Equator.Quiet.Sphere

namespace Patch

variable {P : Tile} (e : Patch P B)
include e

theorem bounded (hx : ‖x‖ ≤ 1) : P.input x ∈ suitable := by
  obtain ⟨ha,hb⟩ := e.inner hx
  have h₁ : 0 < first P x := lt_of_lt_of_le (by norm_num) ha.1
  have h₂ : 0 < second P x := lt_of_lt_of_le (by norm_num) hb.1
  have h₃ := (stretch_range e.curve.le (P.source x) e.time).1
  have hf := e.fast
  have hv := mul_pos (exp_pos P.t) (J_pos e.curve.le (P.source x) e.time.1)
  have hs : 0 < stretch P.s (P.source x) P.u := one_pos.trans_le h₃
  change (P.speed^3/P.density x) ∈ Icc (0:ℝ) 64 ∧ P.scale x ∈ Icc (1/64:ℝ) 64 ∧
    P.tilt x ∈ closedBall (0:Point 2) (1/100)
  rw [Tile.density,jacobian,e.width_ratio,mem_closedBall_zero_iff]
  refine ⟨⟨by positivity,?_⟩,⟨?_,?_⟩,(skew_bound _ e.time e.sensor.1.le).trans e.sensor.2⟩
  · rw [div_le_iff₀ (mul_pos (pow_pos hv _) hs)]
    have hq := pow_le_pow_left₀ hf.le (e.slow hx) 3
    rw [mul_pow] at hq
    linarith only [hq,pow_pos hv 3,le_mul_of_one_le_right (pow_pos hv 3).le h₃]
  · rw [le_div_iff₀ h₁]
    linarith only [pow_le_pow_left₀ (by norm_num) hb.1 2,ha.2]
  rw [div_le_iff₀ h₁]
  linarith only [pow_le_pow_left₀ h₂.le hb.2 2,ha.1]

def mark (P : Tile) (B : ℝ) := B⁻¹ • P.sample 0

theorem localized (hx : ‖x‖ ≤ 1) :
    dist (P.sample x) (B • mark P B) + 768*P.width ≤ B := by
  rw [mark,smul_inv_smul₀ e.unit.ne']
  linarith only [e.drift hx,e.narrow,e.size,e.unit]

omit e in
theorem regular :
    ∃ L ≥ (1:ℝ), ∀ {P B}, Patch P B → Tile.Regular P B L (mark P B) := by
  obtain ⟨L,hL,h⟩ := model_uniform
  refine ⟨L,hL,?_⟩
  intro P B e
  refine ⟨e.curve,e.time,e.sensor,e.positive,e.fast,e.width,e.unit,hL,
    fun _ hx => e.slow hx,fun _ hx => e.bounded hx,fun _ hx => e.localized hx,?_⟩
  intro x hx y hy
  rw [e.exact_model,e.exact_model]
  exact (h _ (e.member hx) _ (e.member hy)).trans
    (mul_le_mul_of_nonneg_left (e.datum_distance hx hy) (zero_le_one.trans hL))

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
