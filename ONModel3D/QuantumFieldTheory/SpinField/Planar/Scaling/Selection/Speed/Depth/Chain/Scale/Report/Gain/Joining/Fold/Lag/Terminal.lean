module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Sweep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Track all simultaneous translates and radii in one finite norm. For the last row, preserve the sharper bound at degree zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Finset PowerSeries WordJet
open Relay (System)
open scoped Classical

variable {Ω κ C : Type} [Fintype Ω] [Fintype κ] [Fintype C]
    {S : C → System Ω κ} {B R : ℝ} {X : C → Ω → Direction}
    {N k : ℕ} {ρ F A L Z η : ℝ}

def band (S : C → System Ω κ) (B R : ℝ) (X : C → Ω → Direction)
    (N k : ℕ) (z : Fin (N+1) × C × κ) : ℝ :=
  coeff k ((S z.2.1).column B R (X z.2.1) z.1 z.2.2)

def budget (κ : Type) [Fintype κ] (k : ℕ) (ρ F A L : ℝ) :=
  F + Fintype.card κ * k * (A * L) * (1-ρ)⁻¹

def fraction (κ : Type) [Fintype κ] (N : ℕ) (ρ Z η : ℝ) :=
  Fintype.card κ * (Z * (1-ρ)⁻¹ + N * η)

structure Terminal (S : System Ω κ) (B R : ℝ) (O X : Ω → Direction) (n k : ℕ)
    (ρ F A Z η : ℝ) : Prop where
  start : |coeff k (observed S B R O (S.transfer 0 n X) n)| ≤ F
  positive : ∀ i < n, ∀ b h, 0 < h → h ≤ k →
    |coeff h (S.term B O i n b)| ≤ A * ρ^(n-i)
  constant : ∀ i < n, ∀ b, |coeff 0 (S.term B O i n b)| ≤ Z * ρ^(n-i) + η

theorem band_le (h : ‖band S B R X N k‖ ≤ L) (i : Fin (N+1)) (c : C) (b : κ) :
    |coeff k ((S c).column B R (X c) i b)| ≤ L := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (band S B R X N k) (i,c,b)).trans h

theorem compare_terminal (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hZ : 0 ≤ Z) (hη : 0 ≤ η) (hl : ∀ h < k, ‖band S B R X N h‖ ≤ L)
    (q : Fin (N+1)) (c : C) (a : κ) (O : Ω → Direction)
    (hp : Terminal (S c) B R ((S c).outside q a - O) (X c) q k ρ F A Z η) :
    |band S B R X N k (q,c,a) - coeff k (observed (S c) B R O (X c) q)| ≤
      budget κ k ρ F A L + fraction κ N ρ Z η * ‖band S B R X N k‖ := by
  have hq := Nat.le_of_lt_succ q.isLt
  have hs := sweep (S c) B R ((S c).outside q a - O) (X c) q k hρ hρ' hA hL
    hp.start hp.positive hp.constant
    (fun i hi b h hh => band_le (hl h hh) ⟨i,hi.trans q.isLt⟩ c b)
    (fun i hi b => band_le (le_refl ‖band S B R X N k‖) ⟨i,hi.trans q.isLt⟩ c b)
    hZ hη (norm_nonneg _)
  rw [observed_sub,map_sub] at hs
  refine hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hη)) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
