module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Mixed

/-! Measure one replacement by a finite sum over complete records.
The bound for replacing all legs is linear in the length of the word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
open WordJet (Direction)
open PowerSeries
variable {ι : Type} (ρ : MvPowerSeries ι ℝ →+* Direction)
    (p : Letter.Pattern A → MvPowerSeries ι ℝ)
open WordJet (testNorm test_one realNorm realNorm_eq coeff_le_radius)

def charge (M : ℕ) (u : Finset (Index w)) (i : Index w) :=
  ∑ o, testNorm M 1 (forecast K Y m w ρ p u o) * testNorm M 1 (error K Y m w ρ p u i o)

theorem cost {M : ℕ} {δ : ℝ}
    (h : ∀ u : Finset (Index w), ∀ i ∉ u, charge K Y m w ρ p M u i ≤ δ)
    (u : Finset (Index w)) :
    testNorm M 1 (mixed K Y m w ρ p u - mixed K Y m w ρ p ∅) ≤ u.card * δ := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have hs : testNorm M 1 (mixed K Y m w ρ p (insert i u) - mixed K Y m w ρ p u) ≤ δ := by
      rw [step K Y m w ρ p hi]
      exact (map_sum_le_sum _ _ _).trans ((sum_le_sum fun _ _ => map_mul_le_mul _ _ _).trans
        (h u i hi))
    rw [← sub_add_sub_cancel _ (mixed K Y m w ρ p u),card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_ * δ)]
    exact (map_add_le_add _ _ _).trans (add_le_add hs ih)

theorem total {M : ℕ} {δ : ℝ}
    (h : ∀ u : Finset (Index w), ∀ i ∉ u, charge K Y m w ρ p M u i ≤ δ) :
    testNorm M 1 ((panel K Y m w).prediction ρ p -
      read ρ p (sites K Y w) (fun x => ∏ i, marker K Y m w i x)) ≤ w.length * δ := by
  simpa only [top,bottom,card_univ,Index,Fintype.card_fin] using cost K Y m w ρ p h univ

theorem power (M j : ℕ) (v : Direction) (B : ℝ) (hB : testNorm M 1 v ≤ B) :
    testNorm M 1 (v^j) ≤ B^j := by
  induction j with
  | zero => simp only [pow_zero,test_one,le_refl]
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (map_mul_le_mul _ _ _).trans
      (mul_le_mul ih hB (apply_nonneg _ _) (pow_nonneg ((apply_nonneg _ _).trans hB) _))

theorem price {M n j : ℕ} (hn : n ≤ M) (x v y : Direction) {B δ : ℝ}
    (hB : testNorm M 1 v ≤ B) (hy : testNorm M 1 y ≤ δ) :
    |coeff n ((x * v^j) * y)| ≤ testNorm M 1 x * B^j * δ := by
  have hc : |coeff n ((x * v^j) * y)| ≤ testNorm M 1 ((x * v^j) * y) := by
    simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm M 1 hn ((x * v^j) * y)
  have hv := (map_mul_le_mul (testNorm M 1) x (v^j)).trans
    (mul_le_mul_of_nonneg_left (power M j v B hB) (apply_nonneg _ _))
  exact hc.trans ((map_mul_le_mul _ _ _).trans
    (mul_le_mul hv hy (apply_nonneg _ _) ((apply_nonneg _ _).trans hv)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
