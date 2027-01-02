module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Read

/-! The signed row kills constants and the ordinary row preserves them. These identities need only the finitely many outgoing coefficients used by the test. -/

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

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem vanishes {U : Reverse.Row A n} (h : U 1 = 0) (z : ℝ) : U (fun _ => z) = 0 := by
  rw [show (fun _ : Word A n => z) = z • (1 : Reverse.Test A n) by
    funext a; simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one],map_smul,h,smul_zero]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
include hT in
theorem signed_constant (hn : n ≤ S s) (z : Direction) :
    coeff k (signed_read T s x i hn (fun _ => z)) = 0 := by
  rw [signed_read,signed_terms]
  exact sum_eq_zero (fun j _ => vanishes (hT _ (Nat.sub_le k j)) (coeff j z))

include hF in
theorem panel_constant (hn : n ≤ S s) (z : Direction) :
    coeff k (panel_read hκ hq F s x i hn (fun _ => z)) = coeff k z := by
  let U := Update.average (positive (hq s i) hκ) (S s)
  let W := fun d => F s x d i
  change coeff k (weighted U W (fun _ => z)) = _
  rw [weighted_terms,sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self k))]
  · rw [Nat.sub_self,weighted_zero]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.constantCoeff_C]
    unfold U
    rw [Update.average_apply,Law.mean_const]
  intro j hj hne
  have hj' := lt_of_le_of_ne (mem_range_succ_iff.mp hj) hne
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hj')
  rw [hd]
  exact (weighted_real U W (fun _ => coeff j z) d).trans
    (vanishes (hF d (by omega)) _)

theorem product_congr {u v : Direction}
    (he : ∀ j ≤ k, coeff j u = coeff j v) (w : Direction) :
    coeff k (u*w) = coeff k (v*w) := by
  rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_congr rfl fun j hj => congrArg (· * coeff (k-j) w) (he j (mem_range_succ_iff.mp hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
