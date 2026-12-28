module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Floor
import Mathlib.Tactic.Ring

/-! The diameter can have a different slope at every finite tip.
Its correction is odd after folding. The matching affine function
on the opposite edge also integrates to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Filter Set Strip MeasureTheory
open scoped Real Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : ClosedSubmodule ℝ H} {ξ : H} {N L D ε : ℝ} {f g : ℝ → ℝ}

theorem affine (b : ℝ) : Excess (fun x => b*x) (fun r => b*(1-2*r)) :=
  ⟨by simp, by fun_prop, by fun_prop, by fun_prop, by ring, by ring⟩

theorem cost_affine (b : ℝ) :
    totalCost (fun x => b*x) (fun r => b*(1-2*r)) = 0 := by
  have he : (∫ r in Ioo (0:ℝ) 1, b * (1 - 2 * r)) = 0 := by
    simpa [arcTrace, source] using arc_mean 0 b 0
  rw [totalCost, he]
  simp [folded]

def Shifted (A : ClosedSubmodule ℝ H) (ξ : H) (N L D ε : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ b : ℝ, Trial A ξ N L D ε (fun u => f u + b*u) (fun r => g r + b*(1-2*r))

omit [CompleteSpace H] in
theorem Trial.shifted (h : Trial A ξ N L D ε f g) : Shifted A ξ N L D ε f g :=
  ⟨0, by simpa only [zero_mul, add_zero] using h⟩

theorem Shifted.lower (h : Shifted A ξ N L D ε f g) (hn : 0 < N) (he : Excess f g) :
    D - ε - (totalCost f g + ε * allowance) / (2 * π) ≤ (form A ξ - L) / N := by
  obtain ⟨b, hb⟩ := h
  have hh := hb.lower hn (he.add (affine b))
  rwa [he.cost_add (affine b), cost_affine, add_zero] at hh

theorem below {z : ℝ → H} {a : ℝ → ClosedSubmodule ℝ H} {w : ℝ → ℝ}
    {d : ℝ → ℝ → ℝ} {c : ℝ} (hn : 0 < N) (he : Excess f g)
    (hd : ∀ x, d x c = (form (a x) (z x) - w x) / N)
    (ht : ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, Shifted (a x) (z x) N (w x) D ε f g) :
    Below d c (D - totalCost f g / (2*π)) := by
  intro b hb
  let F := fun ε => D - ε - (totalCost f g + ε * allowance) / (2*π)
  have hc : Continuous F := by unfold F; fun_prop
  have hz : b < F 0 := by simpa only [F, zero_mul, sub_zero, add_zero] using hb
  obtain ⟨ε, hε, he'⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    (hc.continuousWithinAt.tendsto.eventually_const_lt hz)).exists
  filter_upwards [ht ε hε] with x hx
  rw [hd]
  exact he'.trans_le (hx.lower hn he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
end
