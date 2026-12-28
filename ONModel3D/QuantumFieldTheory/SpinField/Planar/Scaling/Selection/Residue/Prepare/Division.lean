module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Local
public import UniqueCFT.Analysis.Rigidity.Hadamard
import Mathlib.Analysis.Analytic.Uniqueness

/-! A coordinate hyperplane is a prime divisor of analytic germs.
The split is proved on the whole real slice before dividing by the
normal coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Metric UniqueCFT.Rigidity
open scoped Topology

variable {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ} {i : ι}

theorem germ_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p q : X → ℝ}
    (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0)
    (he : ∀ᶠ x in 𝓝 0, p x * q x = 0) :
    (∀ᶠ x in 𝓝 0, p x = 0) ∨ ∀ᶠ x in 𝓝 0, q x = 0 := by
  by_cases h : ∀ᶠ x in 𝓝 0, p x = 0
  · exact Or.inl h
  right
  obtain ⟨r,hr,ha⟩ := eventually_nhds_iff_ball.mp
    (hp.eventually_analyticAt.and (hq.eventually_analyticAt.and (eventually_eventually_nhds.mpr he)))
  have hn : ∃ x ∈ ball (0:X) r, p x ≠ 0 := by
    by_contra! hh
    exact h ((eventually_mem_set.mpr (ball_mem_nhds (0:X) hr)).mono fun x hx => hh x hx)
  obtain ⟨x,hx,hn⟩ := hn
  have he' : q =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(ha x hx).1.continuousAt.eventually_ne hn,(ha x hx).2.2] with y h₁ h₂
    exact (mul_eq_zero.mp h₂).resolve_left h₁
  have hq' : AnalyticOnNhd ℝ q (ball 0 r) := fun y hy => (ha y hy).2.1
  exact (eventually_mem_set.mpr (ball_mem_nhds (0:X) hr)).mono
    fun _ h => hq'.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hx he' h

def Vanishes (i : ι) (f : (ι → ℝ) → ℝ) : Prop := ∀ᶠ y in 𝓝 0, y i = 0 → f y = 0

variable [DecidableEq ι]

def replace (i : ι) (x : (ι → ℝ) × ℝ) : ι → ℝ := Function.update x.1 i x.2

theorem replace_analytic (i : ι) : AnalyticAt ℝ (replace i) 0 := by
  apply AnalyticAt.pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [replace,Function.update_self]
    exact analyticAt_snd
  simp only [replace,Function.update_of_ne h]
  exact (coord j).comp_of_eq (f := Prod.fst) (x := (0 : (ι → ℝ) × ℝ)) analyticAt_fst rfl

omit [Fintype ι] in
theorem replace_zero (i : ι) : replace i 0 = 0 := by
  funext j
  by_cases h : j = i <;> simp [replace,h]

theorem hyperplane (i : ι) (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : Vanishes i (fun x => f x * g x)) : Vanishes i f ∨ Vanishes i g := by
  let a := fun x : ι → ℝ => replace i (x,0)
  have ha : AnalyticAt ℝ a 0 := (replace_analytic i).comp_of_eq
    (f := fun x : ι → ℝ => (x,0)) (x := 0) (analyticAt_id.prod analyticAt_const) rfl
  have h₀ : a 0 = 0 := replace_zero i
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  have he : ∀ᶠ x in 𝓝 0, (f ∘ a) x * (g ∘ a) x = 0 := by
    filter_upwards [ht.eventually h] with x hx
    exact hx (by simp [a,replace])
  have hv (u : (ι → ℝ) → ℝ) (hu : ∀ᶠ x in 𝓝 0, (u ∘ a) x = 0) : Vanishes i u := by
    filter_upwards [hu] with x hx hi
    have hw : a x = x := by simp [a,replace,← hi]
    rwa [Function.comp_apply,hw] at hx
  exact (germ_mul (hf.comp_of_eq ha h₀) (hg.comp_of_eq ha h₀) he).imp (hv f) (hv g)

theorem divide (hf : AnalyticAt ℝ f 0) (h : Vanishes i f) :
    ∃ u, AnalyticAt ℝ u 0 ∧ f =ᶠ[𝓝 0] fun x => x i * u x := by
  let a := fun x : ι → ℝ => (x,x i)
  have ha : AnalyticAt ℝ a 0 := analyticAt_id.prod (coord i)
  have he : AnalyticAt ℝ (f ∘ replace i) (0,0) :=
    hf.comp_of_eq (replace_analytic i) (replace_zero i)
  refine ⟨_,(Hadamard.analytic_quotient he).comp_of_eq ha rfl,?_⟩
  have hb : AnalyticAt ℝ (fun x : ι → ℝ => replace i (x,0)) 0 :=
    (replace_analytic i).comp_of_eq (f := fun x : ι → ℝ => (x,0)) (x := 0)
      (analyticAt_id.prod analyticAt_const) rfl
  have ht := hb.continuousAt.tendsto
  rw [show replace i (0,0) = 0 from replace_zero i] at ht
  filter_upwards [ha.continuousAt.tendsto.eventually (Hadamard.expand he),ht.eventually h]
    with x hx hz
  have hw : (f ∘ replace i) (x,0) = 0 := hz (by simp [replace])
  have hu : replace i (a x) = x := by simp [replace,a]
  change f (replace i (a x)) = (f ∘ replace i) (x,0) + x i * _ at hx
  rwa [hu,hw,zero_add] at hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
