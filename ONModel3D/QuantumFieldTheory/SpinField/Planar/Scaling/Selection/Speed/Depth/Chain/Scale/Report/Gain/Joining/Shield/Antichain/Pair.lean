module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Scheduled
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare two physical prices by the same empty continuation. The last scalar cancels before the test is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop


open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

theorem shared (hc : Cluster L ℓ N A l) (hn : (names L ℓ l A).card ≤ n)
    (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : y*r ≤ 1)
    (hB : 0 ≤ B) (hp : B ≤ 4*(cap b r n * a^χ))
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hf : 2*w*C*δ ≤ r)
    (hl : Layer B w h (schedule C δ) 0 (register A) x z₀)
    (hl' : Layer B w h (schedule C δ) 0 (register A) z z₀) :
    Resolved x z b r n a χ y D := by
  have h₀ := zero_le_one.trans hy
  have hd := budget h₀ hC hδ hf h
  have hpay := (price A h).trans ((reserved hc).trans hn)
  have hn' : ∀ j, 0 ≤ schedule C δ j := fun _ => by unfold schedule; positivity
  have hx := (hl.stopped hn' h₀ (hd.trans hs) hpay).error hy hB
  have hz := (hl'.stopped hn' h₀ (hd.trans hs) hpay).error hy hB
  have hm := multiplier_pos
  have hi : 0 ≤ initialRate (y*r) D := by unfold initialRate; positivity
  have h₂ : remaining w y (schedule C δ) 0 h ≤ initialRate (y*r) D + r*y := by
    rw [mul_comm r y]
    exact hd.trans (le_add_of_nonneg_left hi)
  refine Or.inr ((mul_le_mul_of_nonneg_left (abs_sub_le x z₀ z) h₀).trans ?_)
  rw [mul_add,abs_sub_comm z₀]
  refine (add_le_add hx hz).trans ?_
  rw [← add_mul]
  exact mul_le_mul (by linarith only [hB,hp])
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)))
    (Real.exp_pos _).le (by linarith only [hB,hp])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
