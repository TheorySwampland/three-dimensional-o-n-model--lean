module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Regular
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Definition
import Mathlib.Tactic

/-! The physical weighted coefficients of center/weaker.md, (1)–(2),
as sums of unit-shell masses with the record likelihood included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal

open MeasureTheory Finset Moderate
open Moderate.Coupling (Distinct)
open Pivot (J u f)

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {p : Site →+ T} {a b c d : Fin N} {S : Finset T} {w : T → ℝ}

open Stiffness.Predict (shell_sum shell_const_mul)

private theorem sum_eq (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
    (S : Finset T) (w : T → ℝ) (ξ : S → ℝ) {F : Vertex T → (Vertex T → SpinSpace N) → ℝ}
    (hF : ∀ k, Continuous (F k)) :
    (∫ σ, Noise.phi S (fun k : T => (σ (.inr k)).val c) ξ *
      (∑ k, w k * F (.inr k) (fun v => (σ v).val)) ∂Record.law (pendantAction β p a b s h)) =
      ∑ k, Pivot.lift w k * Wick.mass (J β p) (u a h)
        (fun y => f β p a b s h c S ξ y * F k y) 1 := by
  rw [← Pivot.mass_f β p hab s h c S ξ (fun y => ∑ k, w k * F (.inr k) y), Pivot.sum_lift]
  have hc := (Pivot.f_smooth β p a b s h c S ξ).continuous
  have he (y : Vertex T → SpinSpace N) :
      f β p a b s h c S ξ y * (∑ k, w k * F (.inr k) y) =
        ∑ k, w k * (f β p a b s h c S ξ y * F (.inr k) y) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [Wick.mass, he]
  rw [shell_sum _ (f := fun k y => w k * (f β p a b s h c S ξ y * F (.inr k) y))
    (fun k => continuous_const.mul (hc.mul (hF _)))]
  exact sum_congr rfl fun k _ => shell_const_mul _ _ _

theorem A_eq (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c : Fin N)
    (S : Finset T) (w : T → ℝ) (i : S) (ξ : S → ℝ) :
    Weak.A S (Record.law (pendantAction β p a b s h)) Sum.inr b c w i ξ =
      ∑ k, Pivot.lift w k * Wick.mass (J β p) (u a h)
        (fun y => f β p a b s h c S ξ y * y (.inr i) b * y k b) 1 := by
  have he := sum_eq β p hab s h c S w ξ
    (F := fun k y => y (.inr i) b * y k b) (fun _ => by fun_prop)
  simp only [mul_assoc]
  refine Eq.trans ?_ he
  unfold Weak.A Weak.weighted Weak.axis
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Hstar_eq (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (s h : ℝ) (c d : Fin N)
    (S : Finset T) (w : T → ℝ) (i j : S) (ξ : S → ℝ) :
    Weak.Hstar S (Record.law (pendantAction β p a b s h)) Sum.inr b c d w i j ξ =
      ∑ k, Pivot.lift w k * Wick.mass (J β p) (u a h)
        (fun y => f β p a b s h c S ξ y * y (.inr i) b * y k b * y (.inr i) d * y (.inr j) d) 1 := by
  have he := sum_eq β p hab s h c S w ξ
    (F := fun k y => y (.inr i) b * y k b * y (.inr i) d * y (.inr j) d)
    (fun _ => by fun_prop)
  simp only [mul_assoc] at he ⊢
  refine Eq.trans ?_ he
  unfold Weak.Hstar Weak.weighted Weak.axis
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal
end
