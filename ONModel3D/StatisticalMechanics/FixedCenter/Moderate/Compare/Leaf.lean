module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Action
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Integration over one pendant, given its lattice spin. The conditional mean of a
reading of the pendant is a reading of the lattice spin, both in the full law and in
the law with given outer projections of other sites,
research/critical-state/work/moderate.md, section 1, items 3 and 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (exchange splice splice_preserving)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N}

/-- The potential of a pendant at the lattice spin `u`. -/
def pull (a b : Fin N) (s h : ℝ) (u t : Spin N) : ℝ :=
  ⟪u.val, t.val⟫_ℝ + h * t.val a + s * planar a b t

/-- The conditional mean of `f` at a pendant, given its lattice spin. -/
def leaf (a b : Fin N) (s h : ℝ) (f : Spin N → ℝ) (u : Spin N) : ℝ :=
  (∫ t, f t * Real.exp (pull a b s h u t) ∂sphereLaw N) /
    ∫ t, Real.exp (pull a b s h u t) ∂sphereLaw N

theorem continuous_pull (a b : Fin N) (s h : ℝ) :
    Continuous fun q : Spin N × Spin N => pull a b s h q.1 q.2 := by
  have hk (k : Fin N) : Continuous fun q : Spin N × Spin N => q.2.val k :=
    (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp continuous_snd)
  exact ((((continuous_subtypeVal.comp continuous_fst).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp continuous_snd))).add (continuous_const.mul (hk a))).add
      (continuous_const.mul (((hk a).pow 2).add ((hk b).pow 2)))

theorem sphere_integrable {f : Spin N → ℝ} (hf : Continuous f) : Integrable f (sphereLaw N) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous_weight (a b : Fin N) (s h : ℝ) (u : Spin N) :
    Continuous fun t => Real.exp (pull a b s h u t) :=
  ((continuous_pull a b s h).comp (continuous_const.prodMk continuous_id)).rexp

theorem weight_pos (a b : Fin N) (s h : ℝ) (u : Spin N) :
    0 < ∫ t, Real.exp (pull a b s h u t) ∂sphereLaw N :=
  integral_exp_pos (sphere_integrable (continuous_weight a b s h u))

theorem continuous_leaf (s h : ℝ) {f : Spin N → ℝ} (hf : Continuous f) :
    Continuous (leaf a b s h f) := by
  have hc {F : Spin N × Spin N → ℝ} (hF : Continuous F) :
      Continuous fun u => ∫ t, F (u, t) ∂sphereLaw N := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := sphereLaw N)
        (f := fun u t => F (u, t)) hF isCompact_univ
  exact (hc (F := fun q => f q.2 * Real.exp (pull a b s h q.1 q.2))
    ((hf.comp continuous_snd).mul (continuous_pull a b s h).rexp)).div₀
      (hc (F := fun q => Real.exp (pull a b s h q.1 q.2)) (continuous_pull a b s h).rexp)
        fun u => (weight_pos a b s h u).ne'

/-- A measure preserving map changes the variable of a continuous reading. -/
theorem integral_transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [SecondCountableTopology Y] {μ : Measure X} {ν : Measure Y} {φ : X → Y}
    (hm : MeasurePreserving φ μ ν) {G : Y → ℝ} (hG : Continuous G) :
    ∫ y, G y ∂ν = ∫ x, G (φ x) ∂μ := by
  rw [← hm.map_eq]
  exact integral_map hm.aemeasurable hG.aestronglyMeasurable

section Site

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Integrate the spin at one site first. -/
theorem integral_site (v : I) {G : (I → Spin N) → ℝ} (hG : Continuous G) :
    ∫ σ, G σ ∂prior I N =
      ∫ σ, ∫ t, G (Function.update σ v t) ∂sphereLaw N ∂prior I N := by
  have hs (σ τ : I → Spin N) : splice {v} σ τ = Function.update σ v (τ v) := by
    funext i
    by_cases hi : i = v
    · subst hi
      simp [splice]
    · simp [splice, hi]
  have hm := measurePreserving_fst.comp (splice_preserving (N := N) ({v} : Finset I))
  have hc : Continuous fun q : (I → Spin N) × (I → Spin N) => G (splice {v} q.1 q.2) := by
    simp only [hs]
    exact hG.comp (continuous_fst.update v ((continuous_apply v).comp continuous_snd))
  have h1 : ∫ σ, G σ ∂prior I N =
      ∫ q, G (splice {v} q.1 q.2) ∂(prior I N).prod (prior I N) := integral_transport hm hG
  rw [h1, integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have he := measurePreserving_eval (fun _ : I => sphereLaw N) v
  have hg : Continuous fun t => G (Function.update σ v t) :=
    hG.comp (continuous_const.update v continuous_id)
  simp only [hs]
  exact (integral_transport he hg).symm

end Site

section Pendant

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (β : ℝ) (p : Site →+ T) (s h : ℝ)

theorem pendant_update (a b : Fin N) (σ : Vertex T → Spin N) (x : T) (t : Spin N) :
    pendantAction β p a b s h (Function.update σ (.inr x) t) =
      pendantAction β p a b s h σ - pull a b s h (σ (.inl x)) (σ (.inr x)) +
        pull a b s h (σ (.inl x)) t := by
  have hl (y : T) : Function.update σ (.inr x) t (.inl y) = σ (.inl y) :=
    Function.update_of_ne Sum.inl_ne_inr _ _
  have hr (F : T → Spin N → ℝ) : ∑ y, F y (Function.update σ (.inr x) t (.inr y)) =
      ∑ y, F y (σ (.inr y)) - F x (σ (.inr x)) + F x t := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
      ← Finset.sum_erase_add _ (fun y => F y (σ (.inr y))) (Finset.mem_univ x),
      Function.update_self, add_sub_cancel_right]
    refine congrArg (· + _) (Finset.sum_congr rfl fun y hy => ?_)
    rw [Function.update_of_ne fun h => (Finset.mem_erase.mp hy).1 (Sum.inr_injective h)]
  have he (τ : Vertex T → Spin N) : exchange source (sink p) (strength β) τ =
      ∑ e : T × Fin 3, β * ⟪(τ (.inl e.1)).val, (τ (.inl (Large.target p e))).val⟫_ℝ +
        ∑ y, ⟪(τ (.inl y)).val, (τ (.inr y)).val⟫_ℝ := by
    rw [exchange, Fintype.sum_sum_type]
    simp only [source, sink, strength, Sum.elim_inl, Sum.elim_inr, one_mul]
  simp only [pendantAction, he, hl, hr fun y s => ⟪(σ (.inl y)).val, s.val⟫_ℝ,
    hr fun _ s => s.val a, hr fun _ s => planar a b s, pull]
  ring

/-- The pendant is replaced by the reading of its lattice spin. -/
theorem integral_pendant (σ : Vertex T → Spin N) (x : T) (f : Spin N → ℝ)
    {G : (Vertex T → Spin N) → ℝ} (hG : ∀ σ t, G (Function.update σ (.inr x) t) = G σ) :
    ∫ t, (fun η => G η * f (η (.inr x))) (Function.update σ (.inr x) t) *
        Real.exp (pendantAction β p a b s h (Function.update σ (.inr x) t)) ∂sphereLaw N =
      ∫ t, (fun η => G η * leaf a b s h f (η (.inl x))) (Function.update σ (.inr x) t) *
        Real.exp (pendantAction β p a b s h (Function.update σ (.inr x) t)) ∂sphereLaw N := by
  have hl (t : Spin N) : Function.update σ (.inr x) t (.inl x) = σ (.inl x) :=
    Function.update_of_ne Sum.inl_ne_inr _ _
  simp only [hG, pendant_update, Function.update_self, hl, Real.exp_add]
  have h1 (A B : ℝ) (F : Spin N → ℝ) :
      ∫ t, A * F t * (B * Real.exp (pull a b s h (σ (.inl x)) t)) ∂sphereLaw N =
        A * B * ∫ t, F t * Real.exp (pull a b s h (σ (.inl x)) t) ∂sphereLaw N := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [h1, h1 _ _ fun _ => leaf a b s h f (σ (.inl x)), integral_const_mul, leaf,
    div_mul_cancel₀ _ (weight_pos a b s h _).ne']

variable {f : Spin N → ℝ} (hf : Continuous f) {x : T} {G : (Vertex T → Spin N) → ℝ}
  (hc : Continuous G) (hG : ∀ σ t, G (Function.update σ (.inr x) t) = G σ)
include hf hc hG

theorem mean_leaf : mean (pendantAction β p a b s h) (fun σ => G σ * f (σ (.inr x))) =
    mean (pendantAction β p a b s h) fun σ => G σ * leaf a b s h f (σ (.inl x)) := by
  have hH := (continuous_pendant β p a b s h).rexp
  refine congrArg (· / partition _) ?_
  rw [integral_site (.inr x) (G := fun σ => G σ * f (σ (.inr x)) *
      Real.exp (pendantAction β p a b s h σ)) ((hc.mul (hf.comp (continuous_apply _))).mul hH),
    integral_site (.inr x) (G := fun σ => G σ * leaf a b s h f (σ (.inl x)) *
      Real.exp (pendantAction β p a b s h σ))
      ((hc.mul ((continuous_leaf s h hf).comp (continuous_apply _))).mul hH)]
  exact integral_congr_ae (ae_of_all _ fun σ => integral_pendant β p s h σ x f hG)

/-- The same replacement when outer projections of other sites are given. -/
theorem look_leaf (hab : a ≠ b) {S : Finset (Vertex T)} (hx : .inr x ∉ S) (σ : Vertex T → Spin N) :
    look hab (pendantAction β p a b s h) (fun σ => G σ * f (σ (.inr x))) S σ =
      look hab (pendantAction β p a b s h) (fun σ => G σ * leaf a b s h f (σ (.inl x))) S σ := by
  have hH := (continuous_pendant β p a b s h).rexp
  have hu (η : Vertex T → Spin N) (y : Vertex T → Circle) (t : Spin N) :
      graft hab S σ (Function.update η (.inr x) t) y =
        Function.update (graft hab S σ η y) (.inr x) t := by
    funext i
    by_cases hi : i = .inr x
    · subst hi
      simp [graft, hx]
    · simp [graft, hi]
  have key {F : (Vertex T → Spin N) → ℝ} (hF : Continuous F) :
      ∫ q, F (graft hab S σ q.1 q.2) ∂(prior (Vertex T) N).prod (XY.product (Vertex T)) =
        ∫ y, ∫ η, ∫ t, F (Function.update (graft hab S σ η y) (.inr x) t) ∂sphereLaw N
          ∂prior (Vertex T) N ∂XY.product (Vertex T) := by
    have h1 := Record.continuous_section hab hF S σ
    rw [integral_prod_symm (fun q => F (graft hab S σ q.1 q.2))
      (h1.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h2 := integral_site (.inr x) (h1.comp (continuous_id.prodMk continuous_const :
      Continuous fun η : Vertex T → Spin N => (η, y)))
    simpa only [Function.comp_apply, id_eq, hu] using h2
  refine congrArg (· / _) ?_
  rw [key (F := fun σ => G σ * f (σ (.inr x)) * Real.exp (pendantAction β p a b s h σ))
      ((hc.mul (hf.comp (continuous_apply _))).mul hH),
    key (F := fun σ => G σ * leaf a b s h f (σ (.inl x)) * Real.exp (pendantAction β p a b s h σ))
      ((hc.mul ((continuous_leaf s h hf).comp (continuous_apply _))).mul hH)]
  exact integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun η =>
    integral_pendant β p s h _ x f hG))

end Pendant

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
