module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the total number of disclosures, the
deterministic score, and the mean loss from replacing their laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Real (log exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {m s n R R' L l N : ℕ} {κ D d c K : ℝ}

theorem Sequence.count (r : Sequence s R n) : n ≤ s*(box (8*R)).card := by
  simpa only [Task,Cell,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective r.task r.injective

def volume (m : ℕ) : ℝ := (32*(width m:ℝ)+1)^3

private theorem card (h : R' ≤ 2*width m*R) :
    ((box (8*R')).card:ℝ) ≤ volume m * (1+(R:ℝ))^3 := by
  rw [box_card,volume,← mul_pow]
  push_cast
  have he : (R':ℝ) ≤ 2*width m*R := by exact_mod_cast h
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [he,Nat.cast_nonneg (α := ℝ) (width m),Nat.cast_nonneg (α := ℝ) R]) 3

structure Budget (s m N : ℕ) (κ d D K c : ℝ) : Prop where
  cost : ∀ {n R R' : ℕ}, R' = 2*width m*R → Sequence s R n →
    price n R' R κ D ≤ K*(1+(R:ℝ))^3
  mean : ∀ {n R L l : ℕ}, L ≤ N*l → Sequence s R n →
    n*(D*(1+(l:ℝ))^3*exp (-(d*l))) ≤ K*(1+(R:ℝ))^3*exp (-(c*L))

theorem budget (s m : ℕ) (κ : ℝ) (hN : 0 < N) (hd : 0 < d) (hD : 0 ≤ D) :
    ∃ K ≥ (1:ℝ), ∃ c > (0:ℝ), Budget s m N κ d D K c := by
  obtain ⟨C,hC,he⟩ := Carrier.power_decay 3 hd
  let B := volume m
  have hB : 0 < B := by unfold B volume; positivity
  let T := 2*(B*|log κ|+B*D)+s*B*(2*|log κ|)
  let U := (s:ℝ)*B*D*C
  let K := max 1 (max T U)
  have hc (R : ℕ) : ((box (8*R)).card:ℝ) ≤ B*(1+(R:ℝ))^3 :=
    card (Nat.le_mul_of_pos_left _ (Nat.mul_pos two_pos (width_pos m)))
  have hn {R n : ℕ} (r : Sequence s R n) : (n:ℝ) ≤ s*(B*(1+(R:ℝ))^3) := by
    refine (Nat.cast_le.mpr r.count).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hc R) (Nat.cast_nonneg _)
  refine ⟨K,le_max_left _ _,d/2/N,by positivity,?_,?_⟩
  · intro n R R' h r
    have hv : ((box (8*R')).card:ℝ) ≤ B*(1+(R:ℝ))^3 := card h.le
    calc
      price n R' R κ D ≤ 2*(B*(1+(R:ℝ))^3*|log κ|+B*(1+(R:ℝ))^3*D) +
          s*(B*(1+(R:ℝ))^3)*(2*|log κ|) := by
        unfold price
        have hc' := hc R
        have hn' := hn r
        gcongr
      _ = T*(1+(R:ℝ))^3 := by unfold T; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  intro n R L l h r
  have hx : d/2/N*L ≤ d/2*l := by
    have ht : (L:ℝ) ≤ (N:ℝ)*l := by exact_mod_cast h
    refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ d/2/N by positivity)).trans_eq ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ s*(B*(1+(R:ℝ))^3)*(D*(C*exp (-(d/2*l)))) := by
      rw [mul_assoc D]
      exact mul_le_mul (hn r) (mul_le_mul_of_nonneg_left (he _ (Nat.cast_nonneg l)) hD)
        (by positivity) (by positivity)
    _ = U*(1+(R:ℝ))^3*exp (-(d/2*l)) := by unfold U; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
      (Real.exp_le_exp.mpr (neg_le_neg hx)) (Real.exp_pos _).le
      (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
