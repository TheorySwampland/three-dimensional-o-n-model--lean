module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Cut.Axis

/-! Directional derivatives of a test along one spin coordinate.
The product rule counts every occurrence, also when labels coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair

open Function Stiffness
open Wick (mass through)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {a b : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {f g : (V → SpinSpace N) → ℝ}
  {d e : V → (V → SpinSpace N) → ℝ}

open PhaseDiagram.Decay.Far.Cut (slope continuous_slope hasFDerivAt_slope)

def Derivative (a : Fin N) (f : (V → SpinSpace N) → ℝ) (d : V → (V → SpinSpace N) → ℝ) : Prop :=
  ∀ i y, HasDerivAt (fun t : ℝ => f (update y i (y i + t • EuclideanSpace.single a 1))) (d i y) 0

def Flat (a : Fin N) (f : (V → SpinSpace N) → ℝ) : Prop :=
  Derivative a f (fun _ _ => 0)

omit [Fintype V] in
theorem flat_of_eq (he : ∀ i y (t : ℝ), f (update y i (y i + t • EuclideanSpace.single a 1)) = f y) :
    Flat a f := by
  intro i y
  simp only [he]
  exact hasDerivAt_const _ _

omit [Fintype V] in
theorem Derivative.mul (hf : Derivative a f d) (hg : Derivative a g e) :
    Derivative a (fun y => f y * g y) (fun i y => d i y * g y + f y * e i y) := by
  intro i y
  simpa only [zero_smul, add_zero, update_eq_self] using (hf i y).fun_mul (hg i y)

omit [Fintype V] in
theorem Flat.mul (hf : Flat a f) (hg : Flat a g) : Flat a (fun y => f y * g y) := by
  simpa only [Flat, zero_mul, mul_zero, add_zero] using Derivative.mul hf hg

omit [DecidableEq V] in
theorem smooth (i : V) (a : Fin N) : ContDiff ℝ 1 fun y : V → SpinSpace N => y i a :=
  (EuclideanSpace.proj a).contDiff.comp (contDiff_apply ℝ (fun _ : V => SpinSpace N) i)

omit [Fintype V] in
theorem derive_axis (j : V) (a : Fin N) :
    Derivative a (fun y : V → SpinSpace N => y j a) (fun i _ => if i = j then 1 else 0) := by
  intro i y
  by_cases hi : i = j
  · subst j
    simpa using ((hasDerivAt_id (0:ℝ)).const_add (y i a))
  · simp only [update_of_ne (Ne.symm hi), ite_eq_right hi]
    exact hasDerivAt_const _ _

omit [Fintype V] in
theorem flat_axis (hab : a ≠ b) (j : V) : Flat a (fun y : V → SpinSpace N => y j b) := by
  refine flat_of_eq fun i y t => ?_
  by_cases hi : i = j
  · subst j
    simp [hab.symm]
  · rw [update_of_ne (Ne.symm hi)]

theorem Derivative.slope_eq (hd : Derivative a f d) (hf : ContDiff ℝ 1 f)
    (i : V) (y : V → SpinSpace N) : slope f i y (EuclideanSpace.single a 1) = d i y := by
  let v : SpinSpace N := EuclideanSpace.single a 1
  have ht : HasDerivAt (fun t : ℝ => y i + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (y i)
  have hs : HasFDerivAt (fun z => f (update y i z)) (slope f i y) (y i + (0:ℝ) • v) := by
    simpa using hasFDerivAt_slope hf i y
  have h := hs.comp_hasDerivAt (0:ℝ) ht
  exact h.unique (hd i y)

theorem Derivative.continuous (hd : Derivative a f d) (hf : ContDiff ℝ 1 f) (k : V) :
    Continuous (d k) :=
  ((continuous_slope hf k).clm_apply continuous_const).congr (hd.slope_eq hf k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair
end
