module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Values
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Relation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! In a moving pairing, one may expand either the probe or the
graph first. This also applies to arbitrary normal measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset
open Magnetic.Germ (sample formal specialize specialize_tail moving_eq)
open scoped Classical

variable {n M : ℕ} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def pair (a : Values n (X →L[ℝ] ℝ)) (v : Values n X) : Jet ℂ n :=
  ∑ j, basis n j * evaluate v (a j)

theorem separate (x : X) (h : ∀ f : X →L[ℝ] ℝ, f x = 0) : x = 0 := by
  obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ x
  exact norm_eq_zero.mp (hf.symm.trans (h f))

variable [Fintype ι] [DecidableEq ι] [CompleteSpace X]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) {x : (ι → ℝ) → X}
    {L : (ι → ℝ) → X →L[ℝ] ℝ}

theorem constant (c : ℝ) (t : Jet ℂ n) :
    specialize ψ (formal (fun _ => c)) * t = c • t := by
  rw [(Magnetic.Germ.realized analyticAt_const).unique (Reference.Substitution.Realizes.const c),
    c_eq_algebraMap,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]

theorem split (hx : AnalyticAt ℝ x 0) (hL : AnalyticAt ℝ L 0) :
    specialize ψ (formal (fun z => L z (x z))) =
      ∑ i, specialize ψ (formal (fun z => L z (expand hn ψ x i))) * basis n i := by
  have he (f : X →L[ℝ] ℝ) :
      ∑ _ : Unit, specialize ψ (formal (f ∘ x)) * 1 =
        ∑ i, specialize ψ (formal (f ∘ (fun _ => expand hn ψ x i))) * basis n i := by
    simp only [Fintype.sum_unique,mul_one,Function.comp_def,constant]
    exact (evaluate_expand hn ψ hx f).symm
  simpa only [Fintype.sum_unique,mul_one] using moving_eq (C := id) (g := fun _ : Unit => x)
    (p := fun i _ => expand hn ψ x i) (v := fun _ => 1) (w := basis n) separate
    (specialize_tail ψ) (fun _ => hx) (fun _ => analyticAt_const) he hL

theorem pair_expand (hL : AnalyticAt ℝ L 0) (hx : AnalyticAt ℝ x 0) :
    pair (expand hn ψ L) (expand hn ψ x) = specialize ψ (formal (fun z => L z (x z))) := by
  let A : X →L[ℝ] (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  have ha := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X)
    (F := (X →L[ℝ] ℝ) →L[ℝ] ℝ) A (x 0)).comp hx
  refine Eq.trans ?_ (split hn ψ hL ha).symm
  unfold pair
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,evaluate_expand hn ψ hx]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
