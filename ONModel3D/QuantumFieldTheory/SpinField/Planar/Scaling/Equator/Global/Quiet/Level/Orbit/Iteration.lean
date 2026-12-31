module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The six reverse pieces are paid at a common scale. Their
nonuniform remainder is consumed at fixed source strength before
taking a uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Real Filter
open Strong.Hinge (Paid Reserve target)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H} {C D l s : ℝ}

def Step (x : H) (M : Set ℂ → VonNeumannAlgebra H) (C : ℝ) : Prop :=
  ∀ {l s b : ℝ}, Scale l s → 0 ≤ b → Paid x M (ratio*l) (thickness (16*s)) 0 b →
    Paid x M l (thickness s) 0 (C*cost l s + 6*b)

def Remainder (x : H) (M : Set ℂ → VonNeumannAlgebra H) (D : ℝ) : Prop :=
  ∀ {l s : ℝ}, Scale l s → Paid x M (ratio*l) (thickness (16*s)) 0 (D/(16*s))

theorem remainder (h : Reserve (target x M) 1 (1/200)) : ∃ D, 0 ≤ D ∧ Remainder x M D := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨2*D,by positivity,fun {l s} hs f F Y hd => ?_⟩
  have he := (h hs.reserve_size 0 (by norm_num [Strong.Hinge.zone])).2
  rw [neg_zero,show D/(16*s/2) = 2*D/(16*s) by rw [div_div_eq_mul_div,mul_comm D]] at he
  exact he f F Y (hd.widen hs.reserve_width)

theorem Step.iterate (h : Step x M C) (hc : 0 < C) (hD : 0 ≤ D) (hr : Remainder x M D)
    (hs : Scale l s) (n : ℕ) :
    Paid x M l (thickness s) 0 (2*C*cost l s + (1/2)^n*(D/s)) := by
  induction n generalizing l s with
  | zero =>
    have hp := zero_lt_one.trans_le hs.one
    refine (h hs (by positivity) (hr hs)).mono ?_
    rw [pow_zero,one_mul,show D/(16*s) = D/s/16 by rw [div_div,mul_comm s]]
    linarith only [mul_pos hc hs.positive,div_nonneg hD hp.le]
  | succ n ih =>
    have hp := zero_lt_one.trans_le hs.one
    have hh := hs.next.positive
    refine (h hs (by positivity) (ih hs.next)).mono ?_
    rw [show D/(16*s) = D/s/16 by rw [div_div,mul_comm s],pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hs.drop hc.le,
      show 0 ≤ ((1:ℝ)/2)^n*(D/s) by positivity]

theorem Step.priced (h : Step x M C) (hc : 0 < C)
    (hr : Reserve (target x M) 1 (1/200)) : Priced x M limit fraction (3*C) := by
  obtain ⟨D,hD,hd⟩ := remainder hr
  intro l hl w hw
  obtain ⟨s,hs,rfl⟩ := fit hl hw
  have ht : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu := ht.mul_const (D/s)
  rw [zero_mul] at hu
  obtain ⟨n,hn⟩ := (hu.eventually_lt_const (mul_pos hc hs.positive)).exists
  rw [← cost_eq]
  exact (h.iterate hc hD hd hs n).mono (by linarith only [hn])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
