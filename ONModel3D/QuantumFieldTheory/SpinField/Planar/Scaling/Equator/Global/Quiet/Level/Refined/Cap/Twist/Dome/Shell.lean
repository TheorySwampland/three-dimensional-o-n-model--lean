module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Inside the contracted chart the auxiliary disk has a fixed
center and strictly increasing radius. Its difference with each
contracting terminal prefix is a strictly expanding open set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart outer)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}
variable {f : ℝ → Set ℂ}

local notation "B" => center q l w e
local notation "d" => depth l w u t
local notation "O" => ball (origin q l w u t e) (radius l w u t)
local notation "I₀" => Ioo (1:ℝ) 2

def shell (q l w u : ℝ) (e : ℂ) (f : ℝ → Set ℂ) (t : ℝ) :=
  ball (center q l w e) (depth l w u t) \ closure (scale u t • f t)

namespace Basis

variable (h : Basis p q u w c l)
include h

theorem available (ht : t ∈ I₀) (he : ‖e‖ = 1)
    (g : Exact.Path u q f) : (shell q l w u e f t).Nonempty := by
  have hp := h.positive
  have ht' : 0 < t := zero_lt_one.trans ht.1
  have hu := mul_pos hp ht'
  have hb := mul_pos h.length h.width
  let x := q+u*t/256
  have hi : q < x := by unfold x; linarith only [hu]
  refine ⟨x • e,mem_ball.mpr ?_,?_⟩
  · rw [center,dist_comm,Exact.offset _ (by linarith only [hi,hb] : q-l*w < x),he,mul_one]
    unfold x depth
    linarith only [hu]
  intro hh
  have hz := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall
    (closure_mono (g.scaled ht) hh))
  rw [norm_smul,Real.norm_of_nonneg (g.pos.trans hi).le,he,mul_one] at hz
  exact hi.not_ge hz

theorem expands (hs : s ∈ I₀) (ht : t ∈ I₀) (hst : s < t)
    (g : Exact.Path u q f) (e : ℂ) :
    closure (shell q l w u e f s) ⊆ shell q l w u e f t := by
  have hl : closure (shell q l w u e f s) ⊆ (scale u s • f s)ᶜ :=
    closure_minimal (fun _ hz hd => hz.2 (subset_closure hd))
      ((g.opened s hs).smul₀ (Exact.positive g.height hs).ne').isClosed_compl
  have hi : depth l w u s < d := by
    unfold depth
    linarith only [mul_lt_mul_of_pos_left hst h.positive]
  exact fun _ hz => ⟨closedBall_subset_ball hi
    (closure_ball_subset_closedBall (closure_mono sdiff_subset hz)),
    fun hd => hl hz (g.shrink s hs t ht hst hd)⟩

end Basis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
