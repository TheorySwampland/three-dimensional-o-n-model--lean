module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Equation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! An equation for a column whose coefficients contain a second unknown. It
is regular when its linear part on the finite unknowns is injective. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Topology

variable {A C E Q S G V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ev : A →L[ℝ] S →L[ℝ] C) (sp : C →L[ℝ] Q →L[ℝ] S) (j : C →L[ℝ] E) {p : E → Q}
    {U₀ : A} {T₀ : C}

/-- A fixed point equation for a column whose coefficients depend on a
second unknown, with a linear normalization of the column. -/
def update (p : E → Q) (x : A × C × E) : A × C × E :=
  (x.1,x.2.1 - ev x.1 (sp x.2.1 (p x.2.2)),j x.2.1)

theorem update_analytic (hp : AnalyticAt ℝ p 0) :
    AnalyticAt ℝ (update ev sp j p) (U₀,T₀,0) := by
  have h₁ : AnalyticAt ℝ (fun x : A × C × E => x.1) (U₀,T₀,0) := analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun x : A × C × E => x.2.1) (U₀,T₀,0) :=
    analyticAt_fst.comp_of_eq analyticAt_snd rfl
  have h₃ : AnalyticAt ℝ (fun x : A × C × E => x.2.2) (U₀,T₀,0) :=
    analyticAt_snd.comp_of_eq analyticAt_snd rfl
  have h₄ : AnalyticAt ℝ (fun x : A × C × E => p x.2.2) (U₀,T₀,0) := hp.comp_of_eq h₃ rfl
  have h₅ := analytic_apply ((sp.analyticAt _).comp h₂) h₄
  have h₆ := analytic_apply ((ev.analyticAt _).comp h₁) h₅
  exact h₁.prod ((h₂.sub h₆).prod ((j.analyticAt _).comp h₂))

theorem update_deriv {q : E →L[ℝ] Q} (hq : HasFDerivAt p q 0) (a : A) (c : C) (s : E) :
    fderiv ℝ (update ev sp j p) (U₀,T₀,0) (a,c,s) =
      (a,c - (ev a (sp T₀ (p 0)) + ev U₀ (sp c (p 0) + sp T₀ (q s))),j c) := by
  let x₀ : A × C × E := (U₀,T₀,0)
  have h₁ : HasFDerivAt (fun x : A × C × E => x.1) (ContinuousLinearMap.fst ℝ A (C × E)) x₀ :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun x : A × C × E => x.2.1)
      ((ContinuousLinearMap.fst ℝ C E).comp (ContinuousLinearMap.snd ℝ A (C × E))) x₀ :=
    hasFDerivAt_fst.comp x₀ hasFDerivAt_snd
  have h₃ : HasFDerivAt (fun x : A × C × E => x.2.2)
      ((ContinuousLinearMap.snd ℝ C E).comp (ContinuousLinearMap.snd ℝ A (C × E))) x₀ :=
    hasFDerivAt_snd.comp x₀ hasFDerivAt_snd
  have h₄ : HasFDerivAt (fun x : A × C × E => p x.2.2) _ x₀ := HasFDerivAt.comp (g := p) x₀ hq h₃
  have h₅ := (sp.hasFDerivAt.comp x₀ h₂).clm_apply h₄
  have h₆ := h₂.sub ((ev.hasFDerivAt.comp x₀ h₁).clm_apply h₅)
  have h₈ : HasFDerivAt (update ev sp j p) _ x₀ := h₁.prodMk (h₆.prodMk (j.hasFDerivAt.comp x₀ h₂))
  rw [h₈.fderiv]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change c - (ev U₀ (sp T₀ (q s) + sp c (p 0)) + ev a (sp T₀ (p 0))) = _
  rw [add_comm (ev U₀ _),add_comm (sp T₀ (q s))]

variable [CompleteSpace A] [FiniteDimensional ℝ C] [FiniteDimensional ℝ E]

/-- If the linearized column equation has only the trivial solution, the
complete equation determines both unknowns from its coefficients. -/
theorem update_equation (hp : AnalyticAt ℝ p 0) {n : E} (l : E →L[ℝ] G →L[ℝ] G)
    (h₁ : ev U₀ (sp T₀ (p 0)) = T₀) (h₂ : j T₀ = n)
    (h₃ : ∀ c s, c = ev U₀ (sp c (p 0) + sp T₀ (fderiv ℝ p 0 s)) → j c = 0 → c = 0 ∧ s = 0)
    {o : V} {U : V → A} (hU : AnalyticAt ℝ U o) (h₀ : U o = U₀) :
    ∃ e : Chart.Equation o G (A × C × E) (A × C × E),
      e.base = (U₀,T₀,0) ∧ e.map = update ev sp j p ∧ (∀ v, e.rhs v = (U v,0,n)) ∧
        ∀ x, e.last x = l x.2.2 := by
  have hC : CompleteSpace C := FiniteDimensional.completeSpace ℝ C
  have hE : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L := fderiv ℝ (update ev sp j p) (U₀,T₀,0)
  have hL (a : A) (c : C) (s : E) := update_deriv ev sp j (U₀ := U₀) (T₀ := T₀)
    hp.differentiableAt.hasFDerivAt a c s
  let N : C × E →ₗ[ℝ] C × E :=
    (LinearMap.snd ℝ A (C × E)).comp ((L : A × C × E →ₗ[ℝ] A × C × E).comp (LinearMap.inr ℝ A (C × E)))
  have hN (y : C × E) : N y = (y.1 - ev U₀ (sp y.1 (p 0) + sp T₀ (fderiv ℝ p 0 y.2)),j y.1) := by
    change (L (0,y.1,y.2)).2 = _
    rw [hL,map_zero,zero_apply,zero_add]
  have hi : Function.Injective N := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    rw [hN] at hy
    obtain ⟨hc,hs⟩ := h₃ y.1 y.2 (sub_eq_zero.mp (congrArg Prod.fst hy)) (congrArg Prod.snd hy)
    exact Prod.ext hc hs
  have hs : Function.Surjective N := LinearMap.injective_iff_surjective.mp hi
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,c,s⟩ hx
    have ha : a = 0 := by
      have := congrArg Prod.fst hx
      rwa [hL] at this
    subst ha
    have : N (c,s) = 0 := congrArg Prod.snd hx
    have hcs := (injective_iff_map_eq_zero N).mp hi (c,s) this
    rw [hcs]
    rfl
  have hsur : Function.Surjective L := by
    intro y
    obtain ⟨x,hx⟩ := hs (y.2 - (L (y.1,0)).2)
    refine ⟨(y.1,0) + (0,x),?_⟩
    rw [map_add]
    refine Prod.ext ?_ ?_
    · change (L (y.1,0,0)).1 + (L (0,x.1,x.2)).1 = y.1
      rw [hL,hL]
      exact add_zero _
    · change (L (y.1,0)).2 + N x = y.2
      rw [hx]
      exact add_sub_cancel _ _
  let R : (A × C × E) ≃L[ℝ] A × C × E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsur)
  refine ⟨⟨(U₀,T₀,0),update ev sp j p,fun v => (U v,0,n),
    l.comp ((ContinuousLinearMap.snd ℝ C E).comp (ContinuousLinearMap.snd ℝ A (C × E))),R,
    update_analytic ev sp j hp,hU.prod (analyticAt_const.prod analyticAt_const),?_,?_⟩,
    rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  · exact (ContinuousLinearEquiv.coe_ofBijective L _ _).symm
  · change (U o,(0 : C),n) = (U₀,T₀ - ev U₀ (sp T₀ (p 0)),j T₀)
    rw [h₀,h₁,h₂,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
