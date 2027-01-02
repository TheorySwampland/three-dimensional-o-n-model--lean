module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Constant
import Mathlib.Tactic.Ring

/-! At the chosen degree a common constant may be removed from the input to both the signed reading and the ordinary covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Jet (Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos discount_one)
open Fold.Potential.Posterior (crop)
open Word.Arm (Sampling)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp)
open Actual.Ancestor.Advance (panel_read weighted weighted_terms read_envelope)
open Backward (signed signed_terms signed_read)
open Reverse (Cost normAt)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N m n k H i s t j r a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y W : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {x : X} {B D E : ℝ}
open Actual.Ancestor.Advance (weighted_zero weighted_real)
open PowerSeries (C coeff_mul)
open UniqueCFT.Report (Law)
variable (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ)
    (hF : ∀ j < k, F s x j i 1 = 0) (hT : ∀ j ≤ k, T s x j i 1 = 0)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem signed_sub (hn : n ≤ S s) (g : Word A n → Direction) (z : Direction) :
    signed_read T s x i hn (fun a => g a - z) =
      signed_read T s x i hn g - signed_read T s x i hn (fun _ => z) := by
  simp only [signed_read,signed,crop,Function.comp_apply,mul_sub,sum_sub_distrib]

theorem panel_sub (hn : n ≤ S s) (g : Word A n → Direction) (z : Direction) :
    panel_read hκ hq F s x i hn (fun a => g a - z) =
      panel_read hκ hq F s x i hn g - panel_read hκ hq F s x i hn (fun _ => z) := by
  simp only [panel_read,weighted,crop,Function.comp_apply,mul_sub,sum_sub_distrib]

theorem panel_product (hn : n ≤ H) (hH : H ≤ S s)
    (g : Word A n → Direction) (V : Word A H → Direction) (z : Direction) :
    panel_read hκ hq F s x i hH (V * crop hn (fun a => g a - z)) =
      panel_read hκ hq F s x i hH (V * crop hn g) -
      panel_read hκ hq F s x i hH V * z := by
  simp only [panel_read,weighted,crop,Function.comp_apply,Pi.mul_apply,mul_sub,
    sum_sub_distrib,sum_mul,mul_assoc]

include hF hT in
theorem center (hn : n ≤ H) (hH : H ≤ S s)
    (g : Word A n → Direction) (V : Word A H → Direction) (z : Direction) :
    coeff k (defect hκ hq F T s x i hn hH (fun a => g a - z) V) =
      coeff k (defect hκ hq F T s x i hn hH g V) := by
  have hh := product_congr (k := k) (u := panel_read hκ hq F s x i (hn.trans hH) (fun _ => z))
    (v := z) (fun j hj => panel_constant hκ hq F s x i (fun l hl => hF l (hl.trans_le hj))
      (hn.trans hH) z) (panel_read hκ hq F s x i hH V)
  rw [mul_comm z] at hh
  rw [defect,defect,signed_sub,panel_product,panel_sub,sub_mul]
  simp only [map_sub,signed_constant T s x i hT,hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
