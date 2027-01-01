module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Combine a detector remainder and an arbitrary finite-degree
estimate before composition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Asymptotics Finset Meet Meet.Green
open scoped Topology

variable {I X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter I} {a : I → ℝ}
    {x v y : I → X} {p : I → FormalMultilinearSeries ℝ X X}
    {q : I → FormalMultilinearSeries ℝ X E} {k m : ℕ}

theorem substitute (ha : PositiveScale l a)
    (hp : Controlled l a p) (hq : Controlled l a q)
    (h₀ : ∀ s, p s 0 = 0) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hx : Input l a x)
    (he : (fun s => x s - jet p m y s) =O[l] fun s => a s^m)
    {u : I → E} {N : ℕ} (hN : N < m)
    (hu : ∃ k ≥ m, (fun s => u s - jet q k x s) =O[l] rate a (m+1/2)) :
    (fun s => u s - jet (fun s => (q s).comp (p s)) m y s) =O[l] fun s => a s^N := by
  obtain ⟨k,hk,hu⟩ := hu
  have ht := rate_small ha (by norm_num : 0 < (9:ℝ)/10)
  have h₁ := hx.lower hq ha hk hu
  have h₂ := perturb hq (hx.small.trans_tendsto ht)
    ((hp.small ha hy h₀ m).trans_tendsto ht) (he.trans (rate_power ha m))
  have h₃ := hp.compose hq ha hy h₀ m
  have hm : (N:ℝ)+1 ≤ m := by exact_mod_cast hN
  have hlow := (rate_mono ha (show (N:ℝ) ≤ m-1/2 by linarith only [hm])).trans (rate_pay ha N)
  have hhigh := (rate_mono ha (show (N:ℝ) ≤ m+1/2 by linarith only [hm])).trans (rate_pay ha N)
  refine (((h₁.trans hhigh).add (h₂.trans hlow)).add (h₃.trans hhigh)).congr_left ?_
  intro s
  rw [sub_add_sub_cancel,sub_add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
