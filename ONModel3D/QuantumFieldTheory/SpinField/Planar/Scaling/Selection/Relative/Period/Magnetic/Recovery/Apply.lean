module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Pair

/-! Operator-valued jets act continuously on all graph jets.
This finite action also describes evaluation on a moving input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Module Finset
open Network.Flow (analytic_apply)
open scoped Classical

variable {n M : ℕ} {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def apply (A : Values n (X →L[ℝ] Y)) : Values n X →L[ℝ] Values n Y :=
  ContinuousLinearMap.pi fun k => ∑ i, ∑ j,
    component k (basis n i * basis n j) • (A i).comp (ContinuousLinearMap.proj j)

theorem apply_at (A : Values n (X →L[ℝ] Y)) (v : Values n X) (k : Index n) :
    apply A v k = ∑ i, ∑ j, component k (basis n i * basis n j) • A i (v j) := by
  simp only [apply,ContinuousLinearMap.pi_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

theorem evaluate_apply (A : Values n (X →L[ℝ] Y)) (v : Values n X) (f : Y →L[ℝ] ℝ) :
    evaluate (apply A v) f = pair (fun i => f.comp (A i)) v := by
  simp only [evaluate,apply_at,map_sum,map_smul,smul_eq_mul,Finset.sum_smul,pair,
    Finset.mul_sum,mul_smul_comm,ContinuousLinearMap.comp_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rhs; rw [← assemble (basis n i * basis n j)]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun k _ => by rw [smul_smul,mul_comm]

variable [Fintype ι] [DecidableEq ι] [CompleteSpace X] [CompleteSpace Y]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {x : (ι → ℝ) → X} {L : (ι → ℝ) → X →L[ℝ] Y}

theorem expand_map (hx : AnalyticAt ℝ x 0) (f : X →L[ℝ] Y) :
    expand hn ψ (f ∘ x) = fun i => f (expand hn ψ x i) := by
  funext i
  apply sub_eq_zero.mp
  refine separate _ fun p => ?_
  rw [map_sub,expand_apply hn ψ ((ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X) (F := Y) f _).comp hx)]
  have he := expand_apply hn ψ hx i (p.comp f)
  exact sub_eq_zero.mpr he.symm

omit [CompleteSpace X] in
theorem expand_ext {v w : Values n X} (h : ∀ f : X →L[ℝ] ℝ, evaluate v f = evaluate w f) :
    v = w := by
  funext i
  apply sub_eq_zero.mp
  refine separate _ fun f => ?_
  have he := congrArg (component i) (h f)
  simp only [evaluate,map_sum,map_smul,component,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    mem_univ,ite_true] at he
  rw [map_sub,he,sub_self]

theorem apply_expand (hL : AnalyticAt ℝ L 0) (hx : AnalyticAt ℝ x 0) :
    apply (expand hn ψ L) (expand hn ψ x) = expand hn ψ (fun z => L z (x z)) := by
  refine expand_ext fun f => ?_
  let T := ContinuousLinearMap.compL ℝ X Y ℝ f
  have ht := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →L[ℝ] Y)
    (F := X →L[ℝ] ℝ) T (L 0)).comp hL
  rw [evaluate_apply,evaluate_expand hn ψ (analytic_apply hL hx)]
  have he := pair_expand hn ψ ht hx
  rw [expand_map hn ψ hL T] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
