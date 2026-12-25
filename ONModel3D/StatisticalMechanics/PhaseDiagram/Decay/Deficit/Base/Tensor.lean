module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The algebra of joint cumulants, Appell tables and tables corrected to third
order, slow/stratum.md and positive/change.md. A table with the slots `ι` is a
function of `ι → V`. The mean is any functional, a state or a posterior law.
Definitions only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Tensor

open Finset

variable {ι V Ω : Type} [DecidableEq ι]

/-- The joint cumulant of the functions in a nonempty block. -/
def cumulant (E : (Ω → ℝ) → ℝ) (f : ι → Ω → ℝ) (B : Finset ι) : ℝ :=
  ∑ π : Finpartition B, (-1) ^ (#π.parts - 1) * ((#π.parts - 1).factorial : ℝ) *
    ∏ A ∈ π.parts, E fun ω => ∏ i ∈ A, f i ω

/-- The derivative in the slots `B` of `exp (-κ)`, for a series with the
coefficients `κ A` on nonempty blocks. -/
def removal (κ : Finset ι → ℝ) (B : Finset ι) : ℝ :=
  ∑ π : Finpartition B, ∏ A ∈ π.parts, -κ A

variable [Fintype ι]

/-- The derivative in all slots of `exp (z · f - κ z)`. -/
def corrected (κ : Finset ι → ℝ) (f : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ S : Finset ι, (∏ i ∈ S, f i ω) * removal κ Sᶜ

/-- The table of joint cumulants. -/
def joint (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : ι → V) : ℝ :=
  cumulant E (fun i => Q (x i)) univ

/-- The Appell table, with all cumulants removed. -/
def appell (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : ι → V) : Ω → ℝ :=
  corrected (cumulant E fun i => Q (x i)) fun i => Q (x i)

/-- The table with the cumulants up to the third order removed. -/
def third (E : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (x : ι → V) : Ω → ℝ :=
  corrected (fun B => if #B ≤ 3 then cumulant E (fun i => Q (x i)) B else 0) fun i => Q (x i)

/-- The square sum norm of a table. -/
def square [Fintype V] (T : (ι → V) → ℝ) : ℝ := Real.sqrt (∑ x, T x ^ 2)

/-- One slot of a table against the other slots. -/
def slot (a : ι) (T : (ι → V) → ℝ) (v : V) (y : {i // i ≠ a} → V) : ℝ :=
  T fun i => if h : i = a then v else y ⟨i, h⟩

/-- The restriction of the slot `a` to a set of sites. -/
def restrict (a : ι) (I : Set V) (T : (ι → V) → ℝ) (x : ι → V) : ℝ := by
  classical exact if x a ∈ I then T x else 0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Tensor
end
