module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Height and spatial oscillation are needed only where the gate is open. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}


structure Height (w : Window) (c : Point 2) (U : ℝ) (Ω : Point 2 → ℝ) : Prop where
  size : 1 ≤ U
  lower : ∀ y, ‖y‖ ≤ 4*w.f →
    -10 ≤ Ω y ∧ 2*log (depth (y-c)) ≤ log U + Ω y
  change : ∀ y z, ‖y‖ ≤ 4*w.f → ‖z‖ ≤ 4*w.f → dist z y ≤ 1 →
    |Ω z - Ω y| ≤ 100 * dist z y^(1/8:ℝ)

def budget (K : ℝ) := K^2 * (exp 100)^3

theorem budget_one (hK : 1 ≤ K) : 1 ≤ budget K :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK)
    (one_le_pow₀ (one_le_exp (by norm_num)))

theorem Height.segment (h : Height w c U Ω) (ho : Optics.Constants F.ν K)
    (hy : ‖y‖ ≤ 4*w.f) (hz : ‖z‖ ≤ 4*w.f) (hd : dist z y ≤ 1)
    (ht : t ∈ uIcc (Ω z) (Ω y)) :
    flux F t ≤ budget K ∧ flux F t ≤ budget K * U^3 * decay (y-c) := by
  have h₁ := h.lower y hy
  have h₂ := h.lower z hz
  have h₃ := (h.change y z hy hz hd).trans
    (mul_le_of_le_one_right (by norm_num) (rpow_le_one dist_nonneg hd (by norm_num)))
  have ht' : -10 ≤ t ∧ Ω y ≤ 100+t := by
    rcases min_le_iff.mp ht.1 with hv|hv
    · exact ⟨h₂.1.trans hv,by linarith only [hv,(abs_le.mp h₃).1]⟩
    exact ⟨h₁.1.trans hv,by linarith only [hv]⟩
  have h₄ := one_le_exp (by norm_num : (0:ℝ) ≤ 100)
  constructor
  · have hh : -log 1 + 2*log (depth 0) ≤ log (exp 100) + t := by
      rw [depth,norm_zero,add_zero,log_one,log_exp]
      linarith only [ht'.1]
    simpa only [flux,budget,decay,depth,norm_zero,add_zero,one_rpow,mul_one] using
      gain_upper ho.price h₄ ⟨one_pos,le_rfl⟩ hh F.t
  have hh : -log 1 + 2*log (depth (y-c)) ≤ log (exp 100*U)+t := by
    rw [log_mul (exp_pos _).ne' (zero_lt_one.trans_le h.size).ne',log_one,log_exp]
    linarith only [h₁.2,ht'.2]
  refine (gain_upper ho.price (one_le_mul_of_one_le_of_one_le h₄ h.size)
    ⟨one_pos,le_rfl⟩ hh F.t).trans_eq ?_
  rw [one_rpow,budget,mul_pow]
  ring

theorem Height.point (h : Height w c U Ω) (ho : Optics.Constants F.ν K)
    (hy : ‖y‖ ≤ 4*w.f) :
    flux F (Ω y) ≤ budget K ∧ flux F (Ω y) ≤ budget K * U^3 * decay (y-c) :=
  h.segment ho hy hy (by simp) right_mem_uIcc

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
