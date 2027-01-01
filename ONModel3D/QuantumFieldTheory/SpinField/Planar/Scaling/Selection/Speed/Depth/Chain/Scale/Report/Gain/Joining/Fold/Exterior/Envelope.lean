module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Bridge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one exponent for the box size and the amplitude before fixing the test budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}

open Marginal.Correction (reciprocal)

theorem growth (k : ℕ) (hC : 0 ≤ C) :
    Growth (penalty k) ∧ Growth (fun z => loss k C (2*cover k z)) := by
  have h₁ := Growth.fixed (C := 1) zero_le_one
  have h₂ := Growth.fixed (C := 2) zero_le_two
  have h₃ := Growth.fixed (show 0 ≤ (k+1:ℝ) by positivity)
  have h₄ : Growth (size k) :=
    h₃.mul ((Growth.fixed (C := 8) (by norm_num)).mul (Growth.self.pow 4))
  have hw : Growth (cover k) := h₃.mul ((h₁.add h₄).pow (k+1))
  have hr {g : ℝ → ℝ} (hg : Growth g) : Growth (fun z => reciprocal k (g z)) :=
    (Growth.fixed (show 0 ≤ (2:ℝ)^k*2 by positivity)).mul ((h₁.add hg).pow (k+1))
  have he : Growth (fun z => Marginal.Correction.loss k (size k z)) :=
    (Growth.fixed (Nat.cast_nonneg k)).mul (((h₁.add h₄).pow (k+1)).mul (h₂.mul h₄))
  have h₀ := h₂.mul hw
  have ht : Growth (fun _ => total k C) :=
    Growth.fixed (by have := charge_pos hC; unfold total; positivity)
  exact ⟨(((hw.mul he).mul (h₂.add ((hw.mul h₂).mul (hr hw)))).mul (hr hw)),
    ((((ht.mul ((h₀.mul h₀).pow 2)).add ((ht.mul (h₀.pow 2)).mul h₀)).mul h₀).mul
      ((hr h₀).mul (hr h₀)))⟩

theorem envelope (k : ℕ) (hC : 0 ≤ C) :
    ∃ K ≥ (1:ℝ), ∃ j : ℕ, ∀ z ≥ (1:ℝ), ∀ B > (0:ℝ), ∀ r n : ℕ, ∀ d c : ℝ,
      bill k r n C z d c B ≤ K*z^j*B*exp (-(min (d/32) (rate r c)*n)) := by
  obtain ⟨hp,hl⟩ := growth k hC
  have hs := (hp.add hl).add hp
  obtain ⟨K,hK,j,hh⟩ := hs
  obtain ⟨_,_,_,hx⟩ := hp
  obtain ⟨_,_,_,hy⟩ := hl
  refine ⟨K,hK,j,fun z hz B hB r n d c => ?_⟩
  have he {u v : ℝ} (hu : 0 ≤ u) (hv : min (d/32) (rate r c) ≤ v) :
      u*B*exp (-(v*n)) ≤ u*B*exp (-(min (d/32) (rate r c)*n)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)))) (by positivity)
  have ht := he (hx z hz).1 (min_le_left ..)
  refine (add_le_add (add_le_add ht (he (hy z hz).1 (min_le_right ..))) ht).trans ?_
  simp only [← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hh z hz).2 hB.le)
    (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
