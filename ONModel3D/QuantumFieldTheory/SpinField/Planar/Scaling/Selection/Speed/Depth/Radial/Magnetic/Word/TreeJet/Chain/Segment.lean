module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Chain.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Feed a one-step mixed-norm estimate into the finite chain comparison. The unmodified suffix keeps all of its geometric weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}

variable {p w : ℕ → ℝ}

def price (L : ℝ) (w p : ℕ → ℝ) (j : ℕ) := w j + L*p j

structure Control (q M ε η z : ℝ) (n : ℕ) (w p : ℕ → ℝ) : Prop where
  local_pos : ∀ j, 0 ≤ w j
  predicted_pos : ∀ j, 0 ≤ p j
  local_first : w 0 ≤ M*z + η
  predicted_first : p 0 ≤ M*z + η
  local_next : ∀ j < n, w (j+1) ≤ M*p j + ε*w j + η
  predicted_next : ∀ j < n, p (j+1) ≤ q*p j + ε*w j + η

theorem Control.nonneg (h : Control q M ε η z n w p) (hl : 0 ≤ L) (i : ℕ) :
    0 ≤ price L w p i :=
  add_nonneg (h.local_pos _) (mul_nonneg hl (h.predicted_pos _))

theorem Control.segment (h : Control a.q M ε η z n w p)
    (hb : Balance a L M ε) (hz : 0 ≤ z) (hη : 0 ≤ η) (hT : 1 ≤ T) :
    Segment a.q a.r a.D (a.r*(a.T*z)) T ((1+L)*η) n
      (fun j m => a.q^m * price L w p j) := by
  have hq := a.positive.le
  have hd := a.uniform
  have he := mul_nonneg (zero_le_one.trans hb.scale) hη
  have hcost (m i : ℕ) :
      a.q^m*((1+L)*η) ≤ (1+L)*η * a.D^i*T := by
    exact (mul_le_of_le_one_left he (pow_le_one₀ hq (a.gap.le.trans a.small))).trans
      ((le_mul_of_one_le_right he (one_le_pow₀ hd)).trans
        (le_mul_of_one_le_right (mul_nonneg he (pow_nonneg (zero_le_one.trans hd) _)) hT))
  constructor
  · intro m _
    have hi := mul_le_mul_of_nonneg_left (hb.first hz h.local_first h.predicted_first)
      (pow_nonneg hq m)
    rw [mul_add _ _ ((1+L)*η)] at hi
    exact hi.trans (add_le_add le_rfl (hcost ..))
  intro j m hj
  have hj' : j < n := by omega
  have hi := hb.advance (h.local_pos j) (h.predicted_pos j) (h.local_next j hj')
    (h.predicted_next j hj')
  have hh := mul_le_mul_of_nonneg_left hi (pow_nonneg hq m)
  rw [mul_add _ _ ((1+L)*η)] at hh
  refine hh.trans (add_le_add (le_of_eq ?_) (hcost ..))
  rw [pow_zero,one_mul,pow_succ]
  unfold price
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
