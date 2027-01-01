module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Bundle
import Mathlib.Tactic.Ring

/-! The signed panel reading and both finite observations preserve the same linear combination of columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}


open WordJet PowerSeries
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Actual.Update.Power (centralMap)
open Posterior (crop)
open Actual.Reverse (Test)
open Center (observe)
open Cell (value)

variable {I : Type} [Fintype I] (c : I → ℝ)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem weighted_sum {s : ℕ} (R₀ : Reverse.Row A s) (H : ℕ → Reverse.Row A s) (hn : n ≤ s)
    (g : I → Word A n → Direction) (G : Word A n → Direction)
    (hg : ∀ z, G z = ∑ j, C (c j) * g j z) :
    Advance.weighted R₀ H (crop hn G) =
      ∑ j, C (c j) * Advance.weighted R₀ H (crop hn (g j)) := by
  simp only [Advance.weighted,crop,Function.comp_apply,hg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem pair_sum {s : ℕ} (R₀ : Reverse.Row A s) (H : ℕ → Reverse.Row A s) (hn : n ≤ s)
    (f : Test A n) (g : I → Word A n → Direction) (G : Word A n → Direction)
    (hg : ∀ z, G z = ∑ j, C (c j) * g j z) :
    pair (fun h => Advance.weighted R₀ H (crop hn h)) f G =
      ∑ j, C (c j) * pair (fun h => Advance.weighted R₀ H (crop hn h)) f (g j) := by
  have he (z : Word A n) : G z * C (f z) = ∑ j, C (c j) * (g j z * C (f z)) := by
    rw [hg,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  rw [pair,weighted_sum c R₀ H hn (fun j z => g j z * C (f z)) _ he,
    weighted_sum c R₀ H hn g G hg,sum_mul,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [pair,mul_sub,mul_assoc,mul_assoc]

variable (W : I → Fields X q) (h : ∀ s x n i, V s x n i = ∑ j, c j • W j s x n i)

include h in
omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem value_sum (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (s : ℕ) (x : X) (i n : ℕ) (y : Word A n) :
    value hκ hq V s x i n y = ∑ j, C (c j) * value hκ hq (W j) s x i n y := by
  ext d
  simp only [value,map_sum,coeff_C_mul,coeff_mk,h,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

include h in
omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem block_sum (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (s : ℕ) (x : X) (i m n : ℕ) (y : Word A (combine n m)) :
    Cell.block hκ hq V s x i m n y = ∑ j, C (c j) * Cell.block hκ hq (W j) s x i m n y := by
  ext d
  let L := (centralMap A m n).comp (Jet.canonical (positive (hq s i) hκ))
  simp only [Cell.block,map_sum,coeff_C_mul,Cell.children_apply]
  change L (V s x d i) y = ∑ j, c j * L (W j s x d i) y
  simp only [h,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
