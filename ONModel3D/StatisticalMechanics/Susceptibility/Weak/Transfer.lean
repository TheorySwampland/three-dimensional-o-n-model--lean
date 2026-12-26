module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Trial
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Estimate

/-! The error in each of the two time-window costs fits the prescribed octave scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Finset Filter
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (torusKernel fieldKernel)
open Window (level radius gradient)
open Torus (frame)
open scoped Topology

variable {N : ℕ+} {i j k l : Fin N} {D β h ε w v s B C : ℝ} {L : Side} {n a : ℕ}
open Response (volume form near far J tailSq shell cost)
open Annulus (width)
open Parameter (δ)

variable {A : ℝ}

def goal (s : ℝ) (a : ℕ) := (Parameter.v s)^2 * s * (width s)^2 * (width s/(a:ℝ))^4

structure Error (P : Trial N β s n a L) (C : ℝ) : Prop where
  root : (∑ x, ∑ y, cost P.b P.T P.graph.K x y) ≤ C * volume L * s * δ s
  square : ∃ R : Cube L → Cube L → ℝ, (∀ x y, 0 ≤ R x y) ∧
    (∀ x y, P.T x y ^ 2 ≤ C * P.graph.K x y ^ 2 + R x y) ∧
    (∑ x, ∑ y, R x y) ≤ C * volume L * (Parameter.v s)^2 * s^3 * δ s / (Parameter.ε s)^2

variable {P : Trial N β s n a L}

theorem source_le (hs : Small P A) (x : Cube L) :
    P.graph.source P.weightAt x ≤ 2*s := by
  refine le_trans ?_ ((P.row x).le.trans hs.mass)
  exact sum_le_sum fun y _ => mul_le_of_le_one_left
    (Probe.K_nonneg P.graph x y) (P.weight (y 0)).2

theorem error_of_probe (hs : Small P A) (hc : Probe.Estimate N β C) : Error P C := by
  have h := hc P.graph P.scale.ε_pos P.scale.v_pos P.scale.v_le
    (lt_of_lt_of_le zero_lt_one P.scale.one_le) (fun x => P.weight (x 0)) (source_le hs)
  exact ⟨h.1,h.2⟩

theorem near_le (hs : Small P A) (he : Error P C) (hC : 0 ≤ C) :
    near n P.T ≤ (2*A+2*C) * volume L * (s/Real.log s) := by
  have h := Response.near_compare P.scale.ε_pos (fun z => (P.weight z).1)
    P.T_nonneg (Probe.K_nonneg P.graph) n
  rw [Response.near_shift P.shift] at h
  have hv := (Response.volume_pos L).le
  refine h.trans ?_
  calc
    _ ≤ 2 * (volume L * (A*(s/Real.log s))) +
        (2 / (Parameter.ε s)^2) * (C*volume L*s*δ s) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hs.near hv) two_pos.le)
        (mul_le_mul_of_nonneg_left he.root (by positivity))
    _ = 2 * (volume L * (A*(s/Real.log s))) +
        2*C*volume L*(s*δ s/(Parameter.ε s)^2) := by ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left P.scale.near (show 0 ≤ 2*C*volume L by positivity)]

theorem far_le (hs : Small P A) (he : Error P C) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    far n P.T ≤ (C*A+C) * volume L * goal s a := by
  obtain ⟨R,hr,hu,he'⟩ := he.square
  have h := Response.far_compare hr hu n
  rw [Response.far_shift P.shift] at h
  have hv := (Response.volume_pos L).le
  have hf := hs.far.trans
    (mul_le_mul_of_nonneg_left (P.scale.far a P.lower P.upper) hA)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf hv) hC) he').trans ?_)
  have hx := mul_le_mul_of_nonneg_left (P.scale.error a P.lower P.upper) (mul_nonneg hC hv)
  unfold goal
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
end
