module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Pick
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Pull

/-! Each term of the row identity is the corresponding contraction of painted
windows. Only an ordinary target leaves a scalar Riemann sum. -/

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
  {n R L : ℕ} {φ : Space → ℝ} {w : Fin n → Space → ℝ} {b : Fin n → Bool}
  {g : Fin n → Fin N → ℝ} {f : Fin N → ℝ}

open Duration (tables)

def term (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (f : Fin N → ℝ) (φ : Space → ℝ) (b : Fin n → Bool)
    (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) (k : Fin n) :=
  average L R w (fun x => newton φ (point R (x k)) * response i j ν R f b g x k)

def pulledTerm (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (f : Fin N → ℝ) (φ : Space → ℝ) (b : Fin n → Bool)
    (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) (k : Fin n) :=
  let t := (palette i b g w k).contract (coefficient i j ν R) (Circle.null i f) φ
  t.1 * paint i j ν L R (t.2 ++ paintTail i b g w k)

theorem Context.term_eq (H : Context i j β ν) (L R : ℕ) (f : Fin N → ℝ) (φ : Space → ℝ)
    (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) (k : Fin n) :
    (term i j ν L R f φ b g w k : ℂ) = (multiplier i j ν R (b k) f (g k) : ℂ) *
      ∫ σ, traceValue i j ν L R φ (b k) (g k) (w k) σ *
        painted i j ν L R (paintTail i b g w k) σ ∂ν.toMeasure := by
  have hi (x : Fin n → Site) : Integrable
      (fun σ => ((weights w R x * newton φ (point R (x k)) : ℝ) : ℂ) *
        value i j ν R (reduced b g x k) σ) ν.toMeasure :=
    (continuous_const.mul (continuous_value _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [trace_product,term,average,Complex.ofReal_sum]
  rw [integral_finsetSum _ fun x _ => hi x,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul,H.integral_value,response]
  push_cast
  ring

theorem mulVec_null (i : Fin N) (f g : Fin N → ℝ) :
    (Matrix.vecMulVec (Circle.null i g) (Circle.null i g)).mulVec (Circle.null i f) =
      (skew i f g : ℂ) • Circle.null i g := by
  rw [Matrix.vecMulVec_mulVec,Circle.null_dot,Circle.skew_comm]
  ext a
  simp [mul_comm]

theorem Context.term_tensor (H : Context i j β ν) (L R : ℕ) (f : Fin N → ℝ) (φ : Space → ℝ)
    (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) (k : Fin n) (hk : b k = true) :
    (term i j ν L R f φ b g w k : ℂ) = pulledTerm i j ν L R f φ b g w k := by
  rw [H.term_eq]
  simp only [pulledTerm,palette,shade,hk,ite_true,Paint.contract,mulVec_null,List.cons_append,
    List.nil_append,paint,List.map_cons,List.prod_cons,Selector.Colour.value_smul,traceValue,painted,
    multiplier,Complex.ofReal_mul]
  simp_rw [mul_assoc (↑(skew i f (g k)) : ℂ)]
  rw [integral_const_mul]
  ring

theorem Context.term_leg (H : Context i j β ν) (L R : ℕ) (f : Fin N → ℝ) (φ : Space → ℝ)
    (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (w : Fin n → Space → ℝ) (k : Fin n) (hk : b k = false) :
    (term i j ν L R f φ b g w k : ℂ) - pulledTerm i j ν L R f φ b g w k =
      (skew i f (g k) : ℂ) * ((sampleMass L R (fun x => w k x * newton φ x) -
        ∫ x, w k x * newton φ x : ℝ) : ℂ) * paint i j ν L R (paintTail i b g w k) := by
  rw [H.term_eq]
  simp only [pulledTerm,palette,shade,hk,Bool.false_eq_true,ite_false,Paint.contract,
    Circle.null_dot,List.nil_append,traceValue,painted,multiplier,mul_one,Complex.ofReal_sub,
    integral_const_mul,paint]
  ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
