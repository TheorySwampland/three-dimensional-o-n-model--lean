module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bound every contracted derivative from samples and a single higher derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}

variable {k j : ℕ} {A B K D t h : ℝ}


def High (k : ℕ) (f : E → ℝ) (D : ℝ) :=
  ∀ x, ‖x‖ ≤ 1 → ∀ v : E, ‖v‖ ≤ 1 →
    |iteratedFDeriv ℝ k f x (fun _ => v)| ≤ D

def Small (f : E → ℝ) (B : ℝ) := ∀ x, ‖x‖ ≤ 1 → |f x| ≤ B

theorem sample (hk : 2 ≤ k) :
    ∃ A ≥ (1:ℝ), ∀ {f : E → ℝ} {B D h : ℝ}, ContDiff ℝ ∞ f →
      Small f B → High k f D → h ∈ Ioc (0:ℝ) 1 → ∀ v : E, ‖v‖ ≤ 1 →
      ∀ j < k, |iteratedFDeriv ℝ j f 0 (fun _ => v)| * h^j ≤
        A * (B + h^k * D) * j.factorial := by
  obtain ⟨A,hA,h⟩ := Source.Expansion.samples hk
  refine ⟨A,hA,?_⟩
  intro f B D h₀ hf hb hd hw v hv j hj
  have hB := (abs_nonneg _).trans (hb 0 (by simp))
  have hD := (abs_nonneg _).trans (hd 0 (by simp) v hv)
  have hp := hw.1
  let c := fun i : ℕ => iteratedFDeriv ℝ i f 0 (fun _ => v) / i.factorial
  have he (t : ℝ) (ht : |t| ≤ h₀) :
      |∑ i ∈ range k, c i * t^i| ≤ B + h₀^k * D := by
    have hu : |t| ≤ 1 := ht.trans hw.2
    have hx : ‖t • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg t) hv).trans hu
    have hr : |f (t • v) - ∑ i ∈ range k, c i * t^i| ≤ |t|^k*D := by
      cases k with
      | zero => omega
      | succ n => exact sample_value hf v hv (fun x h => hd x h v hv) hu
    have hh := abs_sub_le (∑ i ∈ range k, c i * t^i) (f (t • v)) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at hh
    rw [add_comm]
    exact hh.trans (add_le_add (hr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ht _) hD)) (hb _ hx))
  have hx := h hp (by positivity) he j hj
  have hz : (0:ℝ) < j.factorial := by positivity
  dsimp only [c] at hx
  rw [abs_mul,abs_div,abs_of_pos hz,abs_of_pos (pow_pos hp _),
    div_mul_eq_mul_div,div_le_iff₀ hz] at hx
  exact hx

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
