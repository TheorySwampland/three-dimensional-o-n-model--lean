module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Limit

/-! The null vectors span the complex vector space. On the transverse
axes use a pair of opposite unit vectors, and allow the real direction itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Matrix (vecMulVec)

/-- Closure under complex linear combinations. -/
structure Linear {E : Type} [Add E] [SMul ℂ E] (P : E → Prop) : Prop where
  add : ∀ {v w}, P v → P w → P (v + w)
  smul : ∀ (z : ℂ) {v}, P v → P (z • v)

section Linear

variable {E : Type} [AddCommGroup E] [Module ℂ E] {P : E → Prop} {u v : E}

theorem Linear.zero (h : Linear P) (hu : P u) : P 0 := by
  simpa only [zero_smul] using h.smul 0 hu

theorem Linear.sub (h : Linear P) (hu : P u) (hv : P v) : P (u - v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add hu (h.smul (-1) hv)

end Linear

def basis (i : Fin N) : Fin N → ℂ := Pi.single i 1

def realVector (g : Fin N → ℝ) : Fin N → ℂ := fun a => g a

theorem null_eq (i : Fin N) {g : Fin N → ℝ} (hg : g i = 0) :
    Circle.null i g = basis i + Complex.I • realVector g := by
  funext a
  by_cases ha : a = i <;> simp [Circle.null,basis,realVector,ha,hg]

theorem axis_zero (h : i ≠ j) : Duration.direction j true i = 0 := by
  exact Pi.single_eq_of_ne h _

theorem axis_complex (j : Fin N) : realVector (Duration.direction j true) = basis j := by
  funext a
  by_cases ha : a = j <;> simp [realVector,basis,Duration.direction,ha]

theorem realVector_neg (g : Fin N → ℝ) : realVector (-g) = -realVector g := by
  funext a
  simp [realVector]

theorem null_zero (i : Fin N) : Circle.null i 0 = basis i := by
  funext a
  by_cases ha : a = i <;> simp [Circle.null,basis,ha]

theorem vector_span {P : (Fin N → ℂ) → Prop} (h : Linear P) (i : Fin N)
    (hP : ∀ g : Fin N → ℝ, (∑ a ∈ Finset.univ.erase i, g a ^ 2 ≤ 1) → P (Circle.null i g))
    (v : Fin N → ℂ) : P v := by
  have hi : P (basis i) := by rw [← null_zero]; exact hP _ (by simp)
  have h1 (a : Fin N) : P (basis a) := by
    by_cases ha : i = a
    · exact ha ▸ hi
    have hv := hP _ (Duration.direction_unit ha true).le
    rw [null_eq i (axis_zero ha),axis_complex] at hv
    have ht := h.smul Complex.I⁻¹ (h.sub hv hi)
    simpa only [add_sub_cancel_left,inv_smul_smul₀ Complex.I_ne_zero] using ht
  rw [← Finset.univ_sum_single v]
  refine Finset.sum_induction _ _ (fun _ _ => h.add) (h.zero hi) (fun a _ => ?_)
  simpa only [basis,← Pi.single_smul,smul_eq_mul,mul_one] using h.smul (v a) (h1 a)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
