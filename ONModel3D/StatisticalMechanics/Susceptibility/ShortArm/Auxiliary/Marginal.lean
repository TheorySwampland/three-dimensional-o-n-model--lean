module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pin.Ratio
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Marginalize the independent auxiliary spins. The real exponential
weight is kept separate from the complex-valued test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary

open MeasureTheory ExternalField
open LeeYang (prior continuous_projection projection)

variable {N : ℕ+} {K I : Type} [Fintype K] [Fintype I]

theorem z_continuous (a : Fin N) (R : ℝ) : Continuous (z a R) := by
  have hc : Continuous fun p : ℝ × Spin N =>
      Real.exp (pin a R p.2 + p.1 * p.2.val a) :=
    (((Pin.continuous_pin a R).comp continuous_snd).add (continuous_fst.mul
      ((EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp continuous_snd)))).rexp
  have hu := continuous_parametric_integral_of_continuous (μ := sphereLaw N)
    (f := fun u (s : Spin N) => Real.exp (pin a R s + u * s.val a)) hc isCompact_univ
  simp only [Measure.restrict_univ] at hu
  exact hu

theorem wire_continuous (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) : Continuous (Wire.action β a Λ w J) :=
  (Mixed.continuous_action β Λ w 0).add (continuous_finsetSum _ fun k _ =>
    (Real.continuous_cosh.comp (continuous_projection (J k) a)).log
      (fun _ => (Real.cosh_pos _).ne'))

def integral (H : (I → Spin N) → ℝ) (X : (I → Spin N) → ℂ) : ℂ :=
  ∫ σ, X σ * (Real.exp (H σ) : ℂ) ∂prior I N

/-- Include a test from the original sites without reading any auxiliary spin. -/
def includeLeft {E : Type} (K : Type) (X : (I → Spin N) → E) (σ : (I ⊕ K) → Spin N) :=
  X (σ ∘ Sum.inl)

theorem marginal (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) (R : ℝ) {X : Pattern N Λ → ℂ} (hX : Continuous X) :
    integral (lift β a Λ w J R) (includeLeft K X) =
      ∫ σ, X σ * (Real.exp (ExternalField.action β Λ w 0 σ) : ℂ) *
        ((∏ k, z a R (projection (J k) a σ) : ℝ) : ℂ) ∂prior ↥Λ N := by
  have : SFinite (prior K N) := instSFiniteOfSigmaFinite
  let e := MeasurableEquiv.sumPiEquivProdPi fun _ : ↥Λ ⊕ K => Spin N
  have hp : MeasurePreserving e.symm ((prior ↥Λ N).prod (prior K N)) (prior (↥Λ ⊕ K) N) :=
    measurePreserving_sumPiEquivProdPi_symm fun _ : ↥Λ ⊕ K => sphereLaw N
  let W (σ : Pattern N Λ) (k : K) (s : Spin N) :=
    Real.exp (pin a R s + projection (J k) a σ * s.val a)
  let G (x : Pattern N Λ × (K → Spin N)) :=
    X x.1 * (Real.exp (ExternalField.action β Λ w 0 x.1) : ℂ) *
      ((∏ k, W x.1 k (x.2 k) : ℝ) : ℂ)
  have hG : Continuous G := by
    refine ((hX.comp continuous_fst).mul (Complex.continuous_ofReal.comp
      ((Mixed.continuous_action β Λ w 0).comp continuous_fst).rexp)).mul
        (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun k _ => ?_))
    exact (((Pin.continuous_pin a R).comp ((continuous_apply k).comp continuous_snd)).add
      (((continuous_projection (J k) a).comp continuous_fst).mul
        ((LeeYang.continuous_bias k a).comp continuous_snd))).rexp
  have he : integral (lift β a Λ w J R) (includeLeft K X) =
      ∫ x, G x ∂(prior ↥Λ N).prod (prior K N) := by
    rw [integral, ← hp.integral_comp']
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [lift, Real.exp_add, Real.exp_sum, Complex.ofReal_mul, ← mul_assoc]
    rfl
  rw [he, integral_prod _ (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only [G]
  rw [integral_const_mul, integral_complex_ofReal]
  have hw : (∫ τ, ∏ k, W σ k (τ k) ∂prior K N) = ∏ k, z a R (projection (J k) a σ) :=
    integral_fintype_prod_eq_prod (E := fun _ : K => Spin N) (μ := fun _ => sphereLaw N) (W σ)
  rw [hw]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary
end
