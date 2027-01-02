module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform bound on a fixed number of bare points enlarges the old joint moment by a fixed exponential factor. No independence of the spins is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}

open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
variable {α C : Type} [Fintype α] [Fintype C] {z : α → ↥S} {f : α → A → Direction}
    {m N B₀ j n b b' : ℕ} {K : Channel (width m) A}
    {Z : Kernel (↥S → A) C} {W' : Set Site}

variable {H G : ℝ}

theorem extra (z : α → ↥S) (hf : ∀ y, testNorm k 1 (values f y) ≤ M)
    (ha : (∑ o, Q.charge P o * testNorm k 1 (a o)^b) ≤ B^b)
    (hM : 0 ≤ M) :
    (∑ o, Q.charge (P.join (bare z)) o * testNorm k 1 (both a f o)^b) ≤ (B*M)^b := by
  rw [Fintype.sum_prod_type,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (pow_nonneg hM _))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← Q.left P (bare z) i,sum_mul,sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (apply_nonneg ..)
    ((map_mul_le_mul _ _ _).trans
      (mul_le_mul_of_nonneg_left (hf y) (apply_nonneg ..))) _).trans_eq (mul_pow ..))
    (Q.charge_nonneg ..)

theorem enlarged (z : α → ↥S) (hH : 0 ≤ H) (hn : Fintype.card α ≤ n)
    (hf : ∀ i y, testNorm k 1 (f i y) ≤ exp (H*j))
    (ha : (∑ o, Q.charge P o * testNorm k 1 (a o)^b) ≤ exp (G*j)^b) :
    (∑ o, Q.charge (P.join (bare z)) o * testNorm k 1 (both a f o)^b) ≤
      exp ((2*(G+n*H))/2*j)^b := by
  have hh (y) : testNorm k 1 (values f y) ≤ exp ((n*H)*j) := by
    rw [mul_assoc,Real.exp_natCast_mul]
    exact (product_bound (Real.exp_pos _).le hf y).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (mul_nonneg hH (Nat.cast_nonneg _))) hn)
  refine (extra z hh ha (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
