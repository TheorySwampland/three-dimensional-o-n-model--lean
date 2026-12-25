module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp

/-! Integrate the pendants of a torus one by one. The lattice spins keep a
common one-site weight, critical-state/work/moderate.md, sections one and
three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T]


theorem continuous_value (b : Fin N) : Continuous fun t : Spin N => t.val b :=
  (EuclideanSpace.proj b).continuous.comp continuous_subtypeVal

theorem abs_value_le (b : Fin N) (t : Spin N) : |t.val b| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere t)

theorem continuous_contact : Continuous fun p : Spin N × Spin N => ⟪p.1.val, p.2.val⟫_ℝ :=
  (continuous_subtypeVal.comp continuous_fst).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp continuous_snd)

/-- Stated separately, since the search tries countable index types first. -/
theorem sfinite_prior (I : Type) [Fintype I] (N : ℕ+) : SFinite (prior I N) :=
  instSFiniteOfSigmaFinite

theorem integral_vertex {F : (Vertex T → Spin N) → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂prior (Vertex T) N) =
      ∫ η, ∫ τ, F (Sum.elim η τ) ∂prior T N ∂prior T N := by
  have _ := sfinite_prior T N
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Vertex T => Spin N)).symm
  have hp : MeasurePreserving e ((prior T N).prod (prior T N)) (prior (Vertex T) N) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : Vertex T => sphereLaw N)
  have he (b a : T → Spin N) : e (b, a) = Sum.elim b a := by
    funext t
    cases t <;> rfl
  rw [← hp.integral_comp' F, integral_prod (fun x => F (e x)) (hp.integrable_comp_of_integrable
    (hF.integrable_of_hasCompactSupport (.of_compactSpace _)))]
  simp only [he]

/-- The weight of the lattice spin `u` after its pendant has been integrated. -/
def weigh (ψ : Spin N → ℝ) (u : Spin N) : ℝ :=
  ∫ t, Real.exp (⟪u.val, t.val⟫_ℝ + ψ t) ∂sphereLaw N

/-- The conditional mean of one coordinate of the pendant at the lattice spin `u`. -/
def pull (ψ : Spin N → ℝ) (b : Fin N) (u : Spin N) : ℝ :=
  (∫ t, t.val b * Real.exp (⟪u.val, t.val⟫_ℝ + ψ t) ∂sphereLaw N) / weigh ψ u

/-- An action of the lattice spins with one pendant at every spin. -/
def attach (A : (T → Spin N) → ℝ) (ψ : T → Spin N → ℝ) (σ : Vertex T → Spin N) : ℝ :=
  A (fun x => σ (.inl x)) +
    ∑ x, (⟪(σ (.inl x)).val, (σ (.inr x)).val⟫_ℝ + ψ x (σ (.inr x)))

section Site

variable {ψ : Spin N → ℝ} (hψ : Continuous ψ)
include hψ

theorem continuous_factor : Continuous fun p : Spin N × Spin N =>
    Real.exp (⟪p.1.val, p.2.val⟫_ℝ + ψ p.2) :=
  (continuous_contact.add (hψ.comp continuous_snd)).rexp

theorem integrable_factor (u : Spin N) {f : Spin N → ℝ} (hf : Continuous f) :
    Integrable (fun t => f t * Real.exp (⟪u.val, t.val⟫_ℝ + ψ t)) (sphereLaw N) :=
  (hf.mul ((continuous_factor hψ).comp
    (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous_partial {f : Spin N → ℝ} (hf : Continuous f) :
    Continuous fun u : Spin N => ∫ t, f t * Real.exp (⟪u.val, t.val⟫_ℝ + ψ t) ∂sphereLaw N := by
  have h := continuous_parametric_integral_of_continuous (μ := sphereLaw N)
    (f := fun (u : Spin N) (t : Spin N) => f t * Real.exp (⟪u.val, t.val⟫_ℝ + ψ t))
    ((hf.comp continuous_snd).mul (continuous_factor hψ)) isCompact_univ
  simpa only [Measure.restrict_univ] using h

theorem weigh_pos (u : Spin N) : 0 < weigh ψ u :=
  integral_exp_pos (by
    simpa only [one_mul] using integrable_factor hψ u (f := fun _ => 1) continuous_const)

theorem continuous_weigh : Continuous (weigh ψ) := by
  have h := continuous_partial hψ (f := fun _ => 1) continuous_const
  simp only [one_mul] at h
  exact h

theorem continuous_pull (b : Fin N) : Continuous (pull ψ b) :=
  (continuous_partial hψ (continuous_value b)).div (continuous_weigh hψ)
    fun u => (weigh_pos hψ u).ne'

end Site

variable {A G : (T → Spin N) → ℝ} {ψ : T → Spin N → ℝ}

omit [Fintype T] in
theorem continuous_lattice : Continuous fun (σ : Vertex T → Spin N) (x : T) => σ (.inl x) :=
  continuous_pi fun x => continuous_apply (Sum.inl x)

theorem continuous_attach (hA : Continuous A) (hψ : ∀ x, Continuous (ψ x)) :
    Continuous (attach A ψ) :=
by
  refine (hA.comp continuous_lattice).add (continuous_finsetSum _ fun x _ => ?_)
  have h : Continuous fun σ : Vertex T → Spin N => (σ (.inl x), σ (.inr x)) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact (continuous_contact.comp h).add ((hψ x).comp (continuous_apply (Sum.inr x)))

theorem integral_attach (hA : Continuous A) (hψ : ∀ x, Continuous (ψ x)) (hG : Continuous G) :
    (∫ σ, G (fun x => σ (.inl x)) * Real.exp (attach A ψ σ) ∂prior (Vertex T) N) =
      ∫ η, G η * Real.exp (A η) * ∏ x, weigh (ψ x) (η x) ∂prior T N := by
  have hc : Continuous fun σ : Vertex T → Spin N =>
      G (fun x => σ (.inl x)) * Real.exp (attach A ψ σ) :=
    (hG.comp continuous_lattice).mul (continuous_attach hA hψ).rexp
  rw [integral_vertex hc]
  refine integral_congr_ae (.of_forall fun η => ?_)
  have h (τ : T → Spin N) : G (fun x => Sum.elim η τ (.inl x)) *
      Real.exp (attach A ψ (Sum.elim η τ)) =
        G η * Real.exp (A η) * ∏ x, Real.exp (⟪(η x).val, (τ x).val⟫_ℝ + ψ x (τ x)) := by
    rw [attach, Real.exp_add, Real.exp_sum, mul_assoc]
    rfl
  simp only [h]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun x (t : Spin N) => Real.exp (⟪(η x).val, t.val⟫_ℝ + ψ x t))]
  rfl

theorem integral_attach_value (hA : Continuous A) (hψ : ∀ x, Continuous (ψ x))
    (hG : Continuous G) (x : T) (b : Fin N) :
    (∫ σ, G (fun x => σ (.inl x)) * (σ (.inr x)).val b * Real.exp (attach A ψ σ)
      ∂prior (Vertex T) N) =
      ∫ η, G η * pull (ψ x) b (η x) * Real.exp (A η) * ∏ y, weigh (ψ y) (η y) ∂prior T N := by
  classical
  have hc : Continuous fun σ : Vertex T → Spin N =>
      G (fun x => σ (.inl x)) * (σ (.inr x)).val b * Real.exp (attach A ψ σ) :=
    ((hG.comp continuous_lattice).mul ((continuous_value b).comp
      (continuous_apply (Sum.inr x)))).mul (continuous_attach hA hψ).rexp
  rw [integral_vertex hc]
  refine integral_congr_ae (.of_forall fun η => ?_)
  let f (y : T) (t : Spin N) : ℝ :=
    (if y = x then t.val b else 1) * Real.exp (⟪(η y).val, t.val⟫_ℝ + ψ y t)
  have h (τ : T → Spin N) : G (fun x => Sum.elim η τ (.inl x)) * (Sum.elim η τ (.inr x)).val b *
      Real.exp (attach A ψ (Sum.elim η τ)) = G η * Real.exp (A η) * ∏ y, f y (τ y) := by
    rw [attach, Real.exp_add, Real.exp_sum]
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Sum.elim_inl, Sum.elim_inr]
    ring
  have hf (y : T) : ∫ t, f y t ∂sphereLaw N =
      (if y = x then pull (ψ x) b (η x) else 1) * weigh (ψ y) (η y) := by
    by_cases hy : y = x
    · subst hy
      simp only [f, ite_true, pull]
      rw [div_mul_cancel₀ _ (weigh_pos (hψ y) _).ne']
    · simp only [f, hy, ite_false, one_mul]
      rfl
  simp only [h]
  rw [integral_const_mul, integral_fintype_prod_eq_prod f]
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Given the lattice spins, a coordinate of a pendant is its conditional mean. -/
theorem mean_attach (hA : Continuous A) (hψ : ∀ x, Continuous (ψ x)) (hG : Continuous G)
    (x : T) (b : Fin N) :
    mean (attach A ψ) (fun σ => G (fun x => σ (.inl x)) * (σ (.inr x)).val b) =
      mean (attach A ψ) fun σ => G (fun x => σ (.inl x)) * pull (ψ x) b (σ (.inl x)) := by
  unfold mean
  rw [integral_attach_value hA hψ hG]
  exact congrArg (· / _) (integral_attach (G := fun η => G η * pull (ψ x) b (η x)) hA hψ
    (hG.mul ((continuous_pull (hψ x) b).comp (continuous_apply x)))).symm

section Torus

variable [AddCommGroup T] (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ)

theorem continuous_planar (a b : Fin N) : Continuous (planar (N := N) a b) :=
  ((continuous_value a).pow 2).add ((continuous_value b).pow 2)

theorem exchange_eq (σ : Vertex T → Spin N) :
    exchange source (sink p) (strength β) σ = Large.action β p (fun x => σ (.inl x)) +
      ∑ x, ⟪(σ (.inl x)).val, (σ (.inr x)).val⟫_ℝ := by
  rw [← Large.Response.exchange_eq, exchange, exchange, Fintype.sum_sum_type]
  simp only [source, sink, strength, Sum.elim_inl, Sum.elim_inr, one_mul]

theorem pendantAction_eq : pendantAction (N := N) β p a b s h =
    attach (Large.action β p) fun _ t => h * t.val a + s * planar a b t := by
  funext σ
  simp only [pendantAction, attach, exchange_eq, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem continuous_pendantAction : Continuous (pendantAction (N := N) β p a b s h) := by
  rw [pendantAction_eq]
  exact continuous_attach (Large.Response.continuous_action β p) fun _ =>
    ((continuous_value a).const_mul h).add ((continuous_planar a b).const_mul s)

end Torus

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
