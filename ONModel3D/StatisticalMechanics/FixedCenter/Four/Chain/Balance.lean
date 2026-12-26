module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Law

/-! Endpoint currents cancel at the center of their original edge.
The bias factor only sees the signed current on its first side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

variable [Fintype E]
  {u v : E → V} {k : Side E → ℝ} {c : Step E m → ℝ} {t : E → ℝ} {n : Flow (Side E)}

theorem conserve (h : base u v k t n ≠ 0) (e : E) :
    Arrow.net n (e,true) = -Arrow.net n (e,false) := by
  have he := Strand.balance (Strand.charge_net h) (.inr e)
  rw [Fintype.sum_prod_type] at he
  rw [sum_eq_single_of_mem e (mem_univ _)] at he
  · simp only [Fintype.sum_bool, Strand.incidence, src, dst, ↓reduceIte,
      zero_sub, reduceCtorEq] at he
    omega
  · intro i _ hi
    simp [Strand.incidence, src, dst, hi]

theorem conserve_normal (h : normal u v k c t n ≠ 0) (e : E) :
    Arrow.net n (e,true) = -Arrow.net n (e,false) :=
  conserve (left_ne_zero_of_mul h) e

theorem conserve_law [Fintype V] (h : law u v k c t n ≠ 0) (e : E) :
    Arrow.net n (e,true) = -Arrow.net n (e,false) :=
  conserve_normal (div_ne_zero_iff.mp h).1 e

def offset (t : E → ℝ) (n : Flow (Side E)) : ℝ :=
  ∑ e, (Arrow.net n (e,true) : ℝ) * (-t e)

theorem shift_eq (t : E → ℝ) (n : Flow (Side E)) :
    Merge.shift (shift t) (Arrow.net n) = offset t n := by
  simp [Merge.shift, Fintype.sum_prod_type, shift, offset]

theorem base_tilt (u v : E → V) (k : Side E → ℝ) (t : E → ℝ) (n : Flow (Side E)) :
    base u v k t n = base u v k 0 n * Real.exp (offset t n) := by
  simp only [base, Merge.atom_eq, Merge.tilt, shift_eq]
  have hz : offset (0 : E → ℝ) n = 0 := by simp [offset]
  rw [hz, Real.exp_zero]
  split <;> simp

theorem normal_tilt (u v : E → V) (k : Side E → ℝ) (c : Step E m → ℝ)
    (t : E → ℝ) (n : Flow (Side E)) :
    normal u v k c t n = normal u v k c 0 n * Real.exp (offset t n) := by
  rw [normal, base_tilt, normal, mul_right_comm]

theorem hasSum_base [Fintype V] (u v : E → V) (k : Side E → ℝ) (t : E → ℝ) :
    HasSum (base u v k t) (Five.Angular.Z (src u v) (dst V) k (shift t) 1) :=
  Arrow.hasSum_atom _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
