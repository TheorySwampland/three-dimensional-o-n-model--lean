module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal.Marginal
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! Lift the existing two-layer theorem separately in the two copies,
using its one-bond dense-range argument with the other copy retained
in each reweighted integral. No independence premise is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal

open MeasureTheory StatisticalMechanics
open Layer (Pair)
open scoped ENNReal NNReal Topology

variable {N : ℕ+}

variable {ρ τ : ProbabilityMeasure (Pair N)} {X Y : Projection N}
  {β : ℝ} {k : Fin 3} {a : ℤ} {G : Test N}

def Matches (ρ τ : ProbabilityMeasure (Pair N)) (X Y : Projection N)
    (k : Fin 3) (a : ℤ) (G : Test N) : Prop :=
  ∀ S : Finset Site, (S : Set Site) ⊆ layers k a (a+1) →
    ∀ F : C(Pattern N S,ℝ), pairValue ρ X Y (observe F) G = pairValue τ X Y (observe F) G

theorem Matches.positive (hm : Matches ρ τ X Y k a G)
    (hβ : 0 < β) (hρ : OneGibbs β ρ X Y) (hτ : OneGibbs β τ X Y)
    (hG : ∀ σ, 0 < G σ) (F : Test N) :
    pairValue ρ X Y F G = pairValue τ X Y F G := by
  have h0 : pairValue ρ X Y 1 G = pairValue τ X Y 1 G :=
    hm ∅ (by simp) 1
  have he : weightedMarginal ρ X Y G hG = weightedMarginal τ X Y G hG := by
    apply eq_of_two_layers hβ (hρ.weighted hG) (hτ.weighted hG) k a
    intro S hS f
    rw [integral_weightedMarginal,integral_weightedMarginal,h0,hm S hS f]
  have hh := congrArg (fun μ : ProbabilityMeasure (SpinConfiguration N) =>
    ∫ σ, F σ ∂μ.toMeasure) he
  rw [integral_weightedMarginal,integral_weightedMarginal,h0] at hh
  exact (div_left_inj₀ (weight_pos τ X Y hG).ne').mp hh

theorem pairValue_shift (ρ : ProbabilityMeasure (Pair N)) (X Y : Projection N)
    (F G : Test N) (c : ℝ) :
    pairValue ρ X Y F (G + ContinuousMap.const _ c) =
      pairValue ρ X Y F G + pairValue ρ X Y F 1 * c := by
  have hx : Continuous fun p => F (X p) := F.continuous.comp X.continuous
  have hy : Continuous fun p => G (Y p) := G.continuous.comp Y.continuous
  simp only [pairValue,ContinuousMap.add_apply,ContinuousMap.const_apply,mul_add,
    ContinuousMap.one_apply,mul_one]
  have h1 : Continuous fun p => F (X p) * G (Y p) := hx.mul hy
  have h2 : Continuous fun p => F (X p) * c := hx.mul continuous_const
  rw [integral_add (h1.integrable_of_hasCompactSupport (.of_compactSpace _))
    (h2.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_mul_const]

theorem Matches.recover (hm : Matches ρ τ X Y k a G)
    (h1 : Matches ρ τ X Y k a 1)
    (hβ : 0 < β) (hρ : OneGibbs β ρ X Y) (hτ : OneGibbs β τ X Y) (F : Test N) :
    pairValue ρ X Y F G = pairValue τ X Y F G := by
  let c := ‖G‖ + 1
  have hp (σ : SpinConfiguration N) : 0 < (G + ContinuousMap.const _ c : Test N) σ := by
    have hh := G.norm_coe_le_norm σ
    rw [Real.norm_eq_abs] at hh
    change 0 < G σ + (‖G‖ + 1)
    linarith [(abs_le.mp hh).1]
  have hc : Matches ρ τ X Y k a (G + ContinuousMap.const _ c) := by
    intro S hS f
    rw [pairValue_shift,pairValue_shift,hm S hS f,h1 S hS f]
  have he := hc.positive hβ hρ hτ hp F
  rw [pairValue_shift,pairValue_shift,h1.positive hβ hρ hτ (fun _ => one_pos) F] at he
  exact add_right_cancel he

theorem pair_eq_of_two_layers (hβ : 0 < β) (hρ : PairGibbs β ρ) (hτ : PairGibbs β τ)
    (k : Fin 3) (a : ℤ)
    (hm : ∀ S T : Finset Site, (S : Set Site) ⊆ layers k a (a+1) →
      (T : Set Site) ⊆ layers k a (a+1) → ∀ (F : C(Pattern N S,ℝ)) (G : C(Pattern N T,ℝ)),
        (∫ p, observe F p.1 * observe G p.2 ∂ρ.toMeasure) =
          ∫ p, observe F p.1 * observe G p.2 ∂τ.toMeasure) :
    ρ = τ := by
  have hleft (T : Finset Site) (hT : (T : Set Site) ⊆ layers k a (a+1))
      (G : C(Pattern N T,ℝ)) : Matches ρ τ (first N) (second N) k a (observe G) :=
    fun S hS F => hm S T hS hT F G
  have h1 : Matches ρ τ (first N) (second N) k a 1 := hleft ∅ (by simp) 1
  have hright (F : Test N) : Matches ρ τ (second N) (first N) k a F := by
    intro T hT G
    rw [value_flip,value_flip τ]
    exact (hleft T hT G).recover h1 hβ (oneGibbs_first hρ) (oneGibbs_first hτ) F
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro F G
  have he := (hright F.toContinuousMap).recover (hright 1) hβ
    (oneGibbs_second hρ) (oneGibbs_second hτ) G.toContinuousMap
  rw [value_flip,value_flip τ] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal
end
