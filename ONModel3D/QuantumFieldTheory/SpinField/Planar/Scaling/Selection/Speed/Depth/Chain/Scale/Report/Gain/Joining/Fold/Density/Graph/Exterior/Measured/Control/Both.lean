module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Marked
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use one support allowance for the upper and lower coefficient rows, including the zero-step physical pairing. -/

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


theorem Placed.mono (h : Placed t₀ z a v R) (hr : R ≤ B) :
    Placed t₀ z a v B := by
  intro hv
  obtain ⟨t,ht⟩ := h hv
  exact ⟨t,ht.label,ht.size.trans hr,ht.clock.trans hr,
    ht.center.trans (Real.exp_le_exp.mpr hr)⟩

def Covers (F : Frame κ) (C : ℝ) : Prop :=
  ∀ (t₀ : F.Tone) (z : Point 2) (R : ℝ), 2 ≤ R →
    ∀ a : ℤ, |(a:ℝ)| ≤ R → radius (z-Limb.origin t₀) ≤ exp R →
    ∀ n : ℕ, (n:ℝ) ≤ R → ∀ i : Fin F.ends.count,
      Placed t₀ z a (F.vacantChain i n) (C*R) ∧
      ∀ j : Fin F.ends.count, Placed t₀ z a (F.bridge i j n) (C*R)

theorem both (hf : Fit F) (hp : Flow.Slot.Placement F (1/3)) :
    ∃ C ≥ (1:ℝ), Covers F C := by
  obtain ⟨D,_,hd⟩ := bridges hf hp
  let C := max 1 (max (allowance F * reserve F) (allowance F * D))
  refine ⟨C,le_max_left ..,?_⟩
  intro t₀ z R hR a ha hz n hn i
  have hl := le_max_right 1 (max (allowance F * reserve F) (allowance F * D))
  have hr : 0 ≤ R := by linarith
  constructor
  · refine (unmarked hf hp hR ha hz i n hn).mono ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans hl) hr
  intro j
  refine (hd t₀ z R (one_le_two.trans hR) a ha hz i j n hn).mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans hl) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Control
end
