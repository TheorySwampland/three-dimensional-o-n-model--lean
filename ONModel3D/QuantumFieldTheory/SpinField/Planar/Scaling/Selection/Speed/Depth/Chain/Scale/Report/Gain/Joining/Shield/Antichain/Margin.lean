module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Carried
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use the reserved parent count to charge the whole experiment once, also when two real measurements share an empty continuation. -/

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

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}

theorem parent_margin (hc : Cluster L ℓ N A l) (hn : (names L ℓ l A).card ≤ n)
    (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : y*r ≤ 1)
    (hB : 0 ≤ B) (hp : B ≤ 4*(cap b r n * a^χ))
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hf : 2*w*C*δ ≤ r)
    (hl : Layer B w h (schedule C δ) 0 (parentRegister A) x z₀)
    (he : y*|z₀-z| ≤ B ∨ Layer B w h (schedule C δ) 0 (parentRegister A) z z₀) :
    Resolved x z b r n a χ y D := by
  have h₀ := zero_le_one.trans hy
  have hd := budget h₀ hC hδ hf h
  have hpay := (parent_price A h).trans ((reserved hc).trans hn)
  have hn' : ∀ j, 0 ≤ schedule C δ j := fun _ => by unfold schedule; positivity
  have hx := (hl.stopped hn' h₀ (hd.trans hs) hpay).error hy hB
  have hm := multiplier_pos
  have hi : 0 ≤ initialRate (y*r) D := by unfold initialRate; positivity
  have h₁ : 1 ≤ exp ((initialRate (y*r) D + r*y)*n) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : remaining w y (schedule C δ) 0 h ≤ initialRate (y*r) D + r*y := by
    rw [mul_comm r y]
    exact hd.trans (le_add_of_nonneg_left hi)
  have hu : y*|z₀-z| ≤ B*exp ((initialRate (y*r) D + r*y)*n) := by
    rcases he with he|he
    · exact he.trans (le_mul_of_one_le_right hB h₁)
    rw [abs_sub_comm]
    exact ((he.stopped hn' h₀ (hd.trans hs) hpay).error hy hB).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))) hB)
  refine Or.inr ((mul_le_mul_of_nonneg_left (abs_sub_le x z₀ z) h₀).trans ?_)
  rw [mul_add]
  refine (add_le_add (hx.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))) hB)) hu).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp,hB]) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
