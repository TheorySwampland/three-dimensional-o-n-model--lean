module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Product
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Trial

/-! The original-plane twist in complex notation, with the shift on the true end of each bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted

open Finset MeasureTheory PhaseDiagram Moderate LeeYang
open Four.Stream
open Large.Plane (localRatio)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ B : ℝ}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)

theorem dot_sub (a b : Fin N) (β t : ℝ) (x y : Spin N) :
    (β:ℂ) * (Normal.dot t (coord a b x) (coord a b y) -
      Normal.dot 0 (coord a b x) (coord a b y)) =
    ((β * (Real.cosh t - 1) * Large.contact a b x y : ℝ) : ℂ) +
      Complex.I * ((β * Real.sinh t * Large.wedge a b x y : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Normal.dot,coord,Real.cosh_eq,Real.sinh_eq,Large.contact,Large.wedge] <;> ring

variable [Fintype E] (G : Graph N V E) (t : E → ℝ)

def bias (σ : V → Spin N) :=
  Complex.exp (Large.twist G.u G.v (fun _ => G.β) G.a G.b t σ)

theorem product (σ : V → Spin N) :
    (∏ e, Complex.exp ((G.β:ℂ) * (Normal.dot (t e) (G.A σ (G.u e) true) (G.A σ (G.v e) true) -
      Normal.dot 0 (G.A σ (G.u e) true) (G.A σ (G.v e) true)))) = bias G t σ := by
  rw [← Complex.exp_sum,bias, Large.twist,Complex.ofReal_sum,Complex.ofReal_sum,
    Finset.mul_sum,← sum_add_distrib]
  exact congrArg _ <| sum_congr rfl fun e _ => dot_sub _ _ _ _ _ _

theorem centers (σ : V → Spin N) :
    (∫ C, Endpoint.mark G t (σ,C) 1 ∂Measure.pi fun e => Normal.gauss G.β (G.μ σ e)) =
      bias G t σ := by
  let f (l : Center E) (z : ℂ) := if l.2 then Endpoint.q (t l.1) (G.A σ (G.u l.1) true) z 1 else 1
  have he (C : Center E → ℂ) : Endpoint.mark G t (σ,C) 1 = ∏ l, f l (C l) := by
    rw [Endpoint.mark_edges, Fintype.prod_prod_type]
    simp [f]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f,Fintype.prod_prod_type,← product]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool]
  simp only [f,ite_true,Bool.false_eq_true,ite_false,integral_const,probReal_univ,one_smul,mul_one]
  exact Endpoint.original G.pos.le _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Tilted
end
