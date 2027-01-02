module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Prepare.Both
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common exponential price survives averaging and multiplication by any scalar with a fixed norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

open Thermal.Dose.Transport.Physical (disc)
variable {M : Set ℂ → VonNeumannAlgebra H}

open MeasureTheory
variable {f : ℝ → H} {φ : ℝ → ℂ} {a : ℂ}
local notation "I" => Icc (-K) K

theorem Prepared.average (hf : Continuous f) (hφ : Continuous φ)
    (hm : (∫ t in I, ‖φ t‖) ≤ 1)
    (he : ∀ t ∈ I, Prepared B Ω (f t) A) :
    Prepared B Ω (∫ t in I, φ t • f t) (2*A) := by
  intro k hk
  have h := Prepare.mean hf hφ hm (Real.exp_pos (A*(2*k))).le (Real.exp_pos (-(2*k)))
    (fun t ht => he t ht _ (by linarith only [hk]))
  exact h.bound (by rw [show A*(2*k) = 2*A*k by ring]) (double_error hk)

theorem Both.average (hf : Continuous f) (hφ : Continuous φ)
    (hm : (∫ t in I, ‖φ t‖) ≤ 1)
    (he : ∀ t ∈ I, Both M Ω (f t) K A) :
    Both M Ω (∫ t in I, φ t • f t) K (2*A) :=
  ⟨Prepared.average hf hφ hm (fun t ht => (he t ht).inner),
    Prepared.average hf hφ hm (fun t ht => (he t ht).outer)⟩

theorem Prepared.scale (h : Prepared B Ω x A) (ha : ‖a‖ ≤ C) :
    Prepared B Ω (a • x) (A*(C+1)+C) := by
  intro k hk
  have hp := (norm_nonneg a).trans ha
  have hh : 1 ≤ (C+1)*k := one_le_mul_of_one_le_of_one_le (by linarith only [hp]) hk
  have he : ‖a‖ ≤ exp (C*k) := ha.trans ((le_mul_of_one_le_right hp hk).trans
    (by linarith only [Real.add_one_le_exp (C*k)]))
  obtain ⟨X,hX,hn,hx⟩ := h _ hh
  refine ⟨a • X,B.toStarSubalgebra.smul_mem hX _,?_,?_⟩
  · rw [norm_smul]
    refine (mul_le_mul he hn (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [_root_.smul_apply,← smul_sub,norm_smul]
  refine (mul_le_mul he hx (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem Both.scale (h : Both M Ω x K A) (ha : ‖a‖ ≤ C) :
    Both M Ω (a • x) K (A*(C+1)+C) :=
  ⟨h.inner.scale ha,h.outer.scale ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
