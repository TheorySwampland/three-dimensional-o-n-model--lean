module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! Coefficientwise integration of the weighted two-parameter equation.
Different degrees may use different target spaces. At a fixed degree
only finitely many lower coefficients are visible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal

open Filter
open scoped Topology

abbrev Degree := ℕ × ℕ

def total (r : Degree) : ℕ := r.1+r.2

def ratio (N : ℕ) (r d : Degree) : ℂ :=
  ((d.2:ℂ) + d.1 * (N+1:ℂ)) / ((r.2:ℂ) + r.1 * (N+1:ℂ))

/-- The base evolves along t. At positive s-degree only the s-derivative
of the control enters the limiting equation. -/
def terminalRatio (r d : Degree) : ℂ :=
  if r.1 = 0 then (d.2:ℂ) / r.2 else (d.1:ℂ) / r.1

theorem ratio_limit {r d : Degree} (hd : d ≤ r) :
    Tendsto (fun N => ratio N r d) atTop (𝓝 (terminalRatio r d)) := by
  by_cases hr : r.1 = 0
  · have hz : d.1 = 0 := Nat.eq_zero_of_le_zero (hd.1.trans_eq hr)
    simp only [ratio,terminalRatio,hr,hz,Nat.cast_zero,zero_mul,add_zero]
    exact tendsto_const_nhds
  rw [terminalRatio,ite_eq_right hr]
  have ht := tendsto_add_mul_div_add_mul_atTop_nhds (d.2:ℂ) r.2 d.1
    (Nat.cast_ne_zero.mpr hr : (r.1:ℂ) ≠ 0)
  simpa only [ratio,Function.comp_def,Nat.cast_succ] using
    ht.comp (tendsto_add_atTop_nat 1)

variable {ι : Type} {E : Degree → Type*}
    [∀ r, TopologicalSpace (E r)] [∀ r, AddCommGroup (E r)] [∀ r, Module ℂ (E r)]

/-- The field value indexed by r and d extracts the coefficient at r-d
and applies it to the control coefficient at d. -/
structure System (ι : Type) (E : Degree → Type*) [∀ r, TopologicalSpace (E r)] where
  initial : E 0
  field : ∀ r : Degree, Degree → (∀ l, E l) → (ι → ℂ) → E r
  continuous : ∀ r d u, Continuous (fun y => field r d y u)
  read : ∀ r, E r → ι → ℂ
  read_continuous : ∀ r i, Continuous (fun y => read r y i)

def lower (r : Degree) (y : ∀ l, E l) : ∀ l, E l :=
  fun l => if total l < total r then y l else 0

variable (D : System ι E) (w : Degree → Degree → ℂ) (a : Degree → ι → ℂ)

def System.solve (D : System ι E) (w : Degree → Degree → ℂ)
    (a : Degree → ι → ℂ) (r : Degree) : E r :=
  if h : r = 0 then h.symm ▸ D.initial else
    ∑ d ∈ (Finset.Iic r).erase 0, w r d • D.field r d
      (fun l => if _hl : total l < total r then System.solve D w a l else 0) (a d)
termination_by total r

theorem System.start : D.solve w a 0 = D.initial := by
  rw [solve,dite_eq_left rfl]

theorem System.step {r : Degree} (hr : r ≠ 0) :
    D.solve w a r = ∑ d ∈ (Finset.Iic r).erase 0,
      w r d • D.field r d (lower r (D.solve w a)) (a d) := by
  rw [solve,dite_eq_right hr]
  simp only [dite_eq_ite]
  rfl

variable [∀ r, ContinuousAdd (E r)] [∀ r, ContinuousSMul ℂ (E r)]

theorem System.tendsto (r : Degree) :
    Tendsto (fun N => D.solve (ratio N) a r) atTop (𝓝 (D.solve terminalRatio a r)) := by
  induction r using WellFounded.induction (measure total).wf with
  | h r ih =>
    by_cases hr : r = 0
    · subst r
      simp only [start]
      exact tendsto_const_nhds
    have ht : Tendsto (fun N => lower r (D.solve (ratio N) a)) atTop
        (𝓝 (lower r (D.solve terminalRatio a))) := by
      apply tendsto_pi_nhds.mpr
      intro l
      by_cases hl : total l < total r
      · simp only [lower,ite_eq_left hl]
        exact ih l hl
      simp only [lower,ite_eq_right hl]
      exact tendsto_const_nhds
    simp only [step _ _ _ hr]
    refine tendsto_finsetSum _ fun d hd => ?_
    exact (ratio_limit (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hd))).smul
      (((D.continuous r d (a d)).tendsto _).comp ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Terminal
end
