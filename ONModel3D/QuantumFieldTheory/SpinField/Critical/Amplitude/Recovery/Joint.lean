module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Mixed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! Recover the law of all projected coordinates and all squared
amplitudes from products with repeated slots. Apply Stone-Weierstrass
to the amplitude factor and product-measure extensionality to the pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record pr continuous_pr measurable_pr)
open Replacement (Controlled)
open scoped unitInterval Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

abbrev Values := Site → I

def position (x : Site) : C(Values,ℝ) :=
  ⟨fun t => (t x).val,continuous_subtypeVal.comp (continuous_apply x)⟩

def monomial (p : Fin k → Site) : C(Values,ℝ) := ∏ r, position (p r)

theorem monomial_cons (x : Site) (p : Fin k → Site) :
    monomial (Fin.cons x p) = position x * monomial p := by
  rw [monomial,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,monomial]

theorem monomial_apply (p : Fin k → Site) (t : Values) :
    monomial p t = ∏ r, (t (p r)).val := by
  rw [monomial,ContinuousMap.prod_apply]
  rfl

private theorem polynomial_zero {L : C(Values,ℝ) →L[ℝ] ℝ}
    (h : ∀ (k : ℕ) (p : Fin k → Site), L (monomial p) = 0)
    {F : C(Values,ℝ)} (hF : F ∈ Algebra.adjoin ℝ (Set.range position)) : L F = 0 := by
  let Z (G : C(Values,ℝ)) := ∀ (k : ℕ) (p : Fin k → Site), L (G * monomial p) = 0
  have hm : ∀ G, Z G → Z (F*G) := by
    refine Algebra.adjoin_induction (p := fun f _ => ∀ G, Z G → Z (f*G)) ?_ ?_ ?_ ?_ hF
    · rintro _ ⟨x,rfl⟩ G hG k p
      rw [mul_comm (position x) G,mul_assoc,← monomial_cons,hG]
    · intro r G hG k p
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_mul_assoc,map_smul,
        hG,smul_zero]
    · intro u v _ _ hu hv G hG k p
      rw [add_mul,add_mul,map_add,hu G hG,hv G hG,zero_add]
    · intro u v _ _ hu hv G hG
      rw [mul_assoc]
      exact hu _ (hv G hG)
  have h1 : Z 1 := fun _ p => by rw [one_mul,h]
  simpa [monomial] using hm 1 h1 0 Fin.elim0

theorem ext_of_monomials {L : C(Values,ℝ) →L[ℝ] ℝ}
    (h : ∀ (k : ℕ) (p : Fin k → Site), L (monomial p) = 0) : L = 0 := by
  let B := Algebra.adjoin ℝ (Set.range position)
  have hs : B.SeparatesPoints := by
    intro u v huv
    obtain ⟨x,hx⟩ := Function.ne_iff.mp huv
    exact ⟨position x,⟨_,Algebra.subset_adjoin (Set.mem_range_self x),rfl⟩,
      fun he => hx (Subtype.ext he)⟩
  have hz : closure (B : Set C(Values,ℝ)) ⊆ {F | L F = 0} :=
    closure_minimal (fun _ hf => polynomial_zero h hf)
      (isClosed_eq L.continuous continuous_const)
  exact ContinuousLinearMap.ext fun F =>
    hz (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hs F)

def joint (i j : Fin N) (τ : SpinConfiguration N) : Record i j × Values :=
  (pr i j τ,square i τ)

theorem continuous_joint (i j : Fin N) : Continuous (joint i j) :=
  (continuous_pr i j).prodMk (continuous_square i)

def functional (ν : ProbabilityMeasure (SpinConfiguration N)) (H : C(Record i j,ℝ)) :
    C(Values,ℝ) →L[ℝ] ℝ :=
  ((testIntegral ν.toMeasure).comp (ContinuousLinearMap.mul ℝ _ (pull i j H))).comp
    (ContinuousMap.compCLM ℝ ℝ ⟨_,continuous_square i⟩)

theorem functional_monomial (ν : ProbabilityMeasure (SpinConfiguration N))
    (H : C(Record i j,ℝ)) (p : Fin k → Site) :
    functional ν H (monomial p) =
      ∫ τ, H (pr i j τ) * ∏ r, (square i τ (p r)).val ∂ν.toMeasure := by
  change (∫ τ, H (pr i j τ) * monomial p (square i τ) ∂ν.toMeasure) = _
  simp only [monomial_apply]

theorem joint_eq (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Controlled β μ) (hν : Controlled β ν)
    (hsμ : Saturated i j β μ) (hsν : Saturated i j β ν)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j)) :
    μ.toMeasure.map (joint i j) = ν.toMeasure.map (joint i j) := by
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro H F
  have he : functional μ H.toContinuousMap = functional ν H.toContinuousMap := by
    apply sub_eq_zero.mp
    apply ext_of_monomials
    intro k p
    rw [sub_apply,functional_monomial,functional_monomial]
    exact sub_eq_zero.mpr (mixed_eq h hb hm hμ hν hsμ hsν hp _ p)
  have hc : Continuous (fun p : Record i j × Values => H p.1 * F p.2) :=
    (H.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd)
  rw [integral_map (continuous_joint i j).aemeasurable hc.aestronglyMeasurable,
    integral_map (continuous_joint i j).aemeasurable hc.aestronglyMeasurable]
  exact DFunLike.congr_fun he F.toContinuousMap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery
end
