module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Schedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply the marked attachment estimate with the actual stopping register. The last scalar is paid separately at the same amplification. -/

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

theorem budget (hy : 0 ≤ y) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (h : 2*w*C*δ ≤ r) (n : ℕ) :
    remaining w y (schedule C δ) 0 n ≤ y*r := by
  rw [remaining,← range_eq_Ico]
  calc
    _ = y*(w*C*δ) * ∑ j ∈ range n, (1/(2:ℝ))^j := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by unfold schedule; ring
    _ ≤ y*(w*C*δ) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
    _ = y*(2*w*C*δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hy

theorem resolved (hc : Cluster L ℓ N A l) (hn : (names L ℓ l A).card ≤ n)
    (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : y*r ≤ 1)
    (hB : 0 ≤ B) (hp : B ≤ 4*(cap b r n * a^χ))
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hf : 2*w*C*δ ≤ r)
    (hl : Layer B w h (schedule C δ) 0 (register A) x z₀)
    (he : y*|z₀-z| ≤ B) : Resolved x z b r n a χ y D := by
  have h₀ := zero_le_one.trans hy
  have hd := budget h₀ hC hδ hf h
  have hx := hl.stopped (fun j => by unfold schedule; positivity) h₀ (hd.trans hs)
    ((price A h).trans ((reserved hc).trans hn))
  have hm := multiplier_pos
  have hi : 0 ≤ initialRate (y*r) D := by unfold initialRate; positivity
  have h₁ : 1 ≤ exp ((initialRate (y*r) D + r*y)*n) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : remaining w y (schedule C δ) 0 h ≤ initialRate (y*r) D + r*y := by
    rw [mul_comm r y]
    exact hd.trans (le_add_of_nonneg_left hi)
  have hp' : 0 ≤ cap b r n * a^χ := by linarith only [hB,hp]
  refine Or.inr ((mul_le_mul_of_nonneg_left (abs_sub_le x z₀ z) h₀).trans ?_)
  rw [mul_add]
  refine (add_le_add ((hx.error hy hB).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))) hB))
    (he.trans (le_mul_of_one_le_right hB h₁))).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp,hp']) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
