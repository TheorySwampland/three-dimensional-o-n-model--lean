module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Charge
import Mathlib.Tactic.Positivity

/-! Weight a bounded operator on each support before summing at
a root. This estimate applies to both parts of the same reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {X : Type} [Fintype X] {c : Canvas X}
    {G : Finset X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : Finset X → ℕ} {A B D R : ℝ} {H : Gas X} {N : X → Finset X}
    {a : ∀ s, G s →L[ℂ] ℂ}

theorem root (f : ∀ s, G s →L[ℂ] E) (hD : 0 ≤ D)
    (h : ∀ s ∈ c.live, ‖f s‖ * exp (A * (d s : ℝ)) ≤ D)
    (z : ↥(c.space ℂ G)) (x : X) :
    ∑ s ∈ c.live with x ∈ s, ‖f s (c.atSet ℂ G s z)‖ * exp (A * (d s : ℝ)) ≤ D * ‖z‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c.root_bound ℂ G z x) hD)
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  refine (mul_le_mul_of_nonneg_right ((f s).le_opNorm _) (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h s (mem_filter.mp hs).1) (norm_nonneg _)

omit [Fintype X] in
theorem touching (c : Canvas X) (h : ∀ i j, H.clash i j → j ∈ N i) :
    ∀ s ∈ c.live, ∀ t ∈ c.live, (blocks H).clash s t →
      ∃ x ∈ s, ∃ y ∈ N x, y ∈ t := by
  intro s hs t _ he
  rcases he with rfl|he
  · obtain ⟨x,hx⟩ := c.active _ hs
    exact ⟨x,hx,x,h _ _ (H.self _),hx⟩
  by_contra hn
  exact he fun i hi j hj hij => hn ⟨i,hi,j,h i j hij,hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
