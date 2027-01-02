module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Duration.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One finite allowance works for both the Gram words and the positive-length bridges. The starting center is arbitrary subject to the same original displacement bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control

open Finset Network Network.Flow
open Flow.Mark (Book Space)
open Flow.Mark.Book (sphere)
open Fold.Time (height extent Fits Enclosed)
open Real (exp log)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {w : Flow.Family} {q : Sphere}
    {R B W : ℝ} {n : ℕ}

open Magnetic.Word.Geometry (Allowed scene loc)
open QFTInfra.Foundation (Point radius)

variable {v : Flow.Family} {t t₀ : F.Tone} {z c : Point 2} {a : ℤ}


theorem bridges (hf : Fit F) (hp : Flow.Slot.Placement F (1/3)) :
    ∃ C ≥ (1:ℝ), ∀ (t₀ : F.Tone) (z : Point 2) (R : ℝ), 1 ≤ R →
      ∀ a : ℤ, |(a:ℝ)| ≤ R → radius (z-Limb.origin t₀) ≤ exp R →
      ∀ i j : Fin F.ends.count, ∀ n : ℕ, (n:ℝ) ≤ R →
        Placed t₀ z a (F.bridge i j n) (allowance F * (C*R)) := by
  obtain ⟨D,hD⟩ := Reconcile.Duration.charge hf
  let L := (∑ i, cost F i) + ∑ j, inner F j
  let C := L + log F.ratio.val + D + 2
  have hh := Real.log_nonneg F.ratio_ge
  have hk : 0 ≤ L :=
    add_nonneg (sum_nonneg fun i _ => cost_nonneg F i) (sum_nonneg fun i _ => inner_nonneg F i)
  have hC : 1 ≤ C := by
    unfold C
    linarith only [hh,hk,Nat.cast_nonneg (α := ℝ) D]
  refine ⟨C,hC,?_⟩
  intro t₀ z R hR a ha hz i j n hn
  have hu := zero_le_one.trans hR
  have hm := le_mul_of_one_le_left hu hC
  have hL : cost F i + inner F j ≤ L := add_le_add
    (single_le_sum (f := cost F) (fun v _ => cost_nonneg F v) (mem_univ i))
    (single_le_sum (f := inner F) (fun v _ => inner_nonneg F v) (mem_univ j))
  have h₁ := mul_nonneg hh hu
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hu
  have h₃ := le_mul_of_one_le_right hk hR
  refine placed (hR.trans hm) (ha.trans hm) ((enclosed F i j n).mono ?_)
    ((hD i j n).trans ?_) ?_ ⟨Book.legal_bridge hf i j n,Book.tuned_bridge hp i j n⟩
  · unfold C
    linarith only [hL,h₃,h₂,hu,mul_le_mul_of_nonneg_right hn hh]
  · unfold C
    linarith only [h₁,h₃,hk,hn,le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) D) hR]
  simpa only [smul_zero,add_zero] using hz.trans (Real.exp_le_exp.mpr hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
