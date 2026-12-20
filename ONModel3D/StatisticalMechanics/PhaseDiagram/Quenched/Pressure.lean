module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Blend
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! Concavity of the mark-averaged finite-volume pressure in the squared
field, continuity/quenched.md, line 97. Put M = 2^(n+1). The rate
is M⁻³⁰, the torus side is M³², and the two intermediate sides are
M¹² and M¹¹. This realizes both powers in the sampling estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

open Set
open scoped Classical
open QuantumFieldTheory.SpinField.Critical.Charge (Residual)

def rate (n : ℕ) : ℝ := ((1/2 : ℝ)^(n+1))^30

def outer (n : ℕ) : ℕ := 32*n+30

def middle (n : ℕ) : ℕ := 12*n+10

def innerIndex (n : ℕ) : ℕ := 11*n+9

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem tendsto_rate : Tendsto rate atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall rate_pos⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).comp (tendsto_add_atTop_nat 1)
  unfold rate
  simpa only [Function.comp_def,zero_pow (by decide : 30 ≠ 0)] using h.pow 30

namespace Perturbation

variable {N : ℕ+} {T : Type} [Fintype T] [AddCommGroup T] (P : Perturbation N)
    {s β : ℝ} {a b : Fin N}

def Admissible : Prop := ∀ k, ConcaveOn ℝ (Icc (-1) 1) (P.V k)

theorem eventually_valid_rate : ∀ᶠ n in atTop, Valid (rate n) P.c :=
  tendsto_rate.eventually (eventually_valid P.coeff)

theorem concaveOn_quotient (hβ : 0 ≤ β) (π : Site →+ T) (hs : Valid s P.c)
    (hP : P.Admissible) (hab : a ≠ b) (hij : P.i ≠ P.j)
    (hi : P.i ≠ a ∧ P.i ≠ b) (hj : P.j ≠ a ∧ P.j ≠ b) :
    ConcaveOn ℝ (Ioi 0) (fun t => P.quotient β π s (Real.sqrt t)) := by
  let u : Residual a b := ⟨P.i,hi⟩
  let v : Residual a b := ⟨P.j,hj⟩
  have huv : u ≠ v := fun h => hij (congrArg Subtype.val h)
  have hc (ω : T → Option (Fin 3)) : ConcaveOn ℝ (Ioi 0) (fun t =>
      mass s P.c ω * Length.logTilt (torusLaw N β π).toMeasure (P.score s (Real.sqrt t) ω)) :=
    (concaveOn_exponent hab huv hβ hs.nonneg π P.δ P.V P.cont hP ω).smul
      (mass_nonneg hs.nonneg P.coeff hs.total ω)
  have hr : ConcaveOn ℝ (Ioi 0) (fun t => P.pressureChange β π s (Real.sqrt t)) := by
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy r t hr ht hrt
    simp only [pressureChange,Finset.smul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ => (hc ω).2 hx hy hr ht hrt
  simp only [quotient,div_eq_inv_mul]
  exact hr.smul (inv_nonneg.mpr (mul_nonneg hs.nonneg (Nat.cast_nonneg _)))

def value (x : ℝ) (ν : Length.Family N β) : ℝ :=
  Length.markedValue Length.familyLaw (Length.coord P.i) (Length.height P.j) P.δ 0 P.c P.V x ν

def optimum (β x : ℝ) : ℝ :=
  sSup (range (P.value (β := β) x))

theorem value_apply (x : ℝ) (ν : Length.Family N β) :
    P.value x ν = x * magnetization ν.val P.i + P.δ * magnetization ν.val P.j +
      ∑ k, P.c k * Length.logTilt ν.val.toMeasure (fun σ => P.mark (some k) (σ 0)) := by
  rw [value,Length.markedValue,← Length.coord_eq_moment P.j,sub_zero]
  rfl

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
