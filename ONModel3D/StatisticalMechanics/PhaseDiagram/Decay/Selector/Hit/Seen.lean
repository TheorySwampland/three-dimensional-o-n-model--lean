module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Finite
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Compact
import Mathlib.Tactic

/-! The conditional expectation of any continuous reading of one site, as a
continuous function of the observed spins on a dyadic torus. Its modulus is uniform
in the volume, so the thermodynamic limit also allows products of the predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins off rest vectors)
open Far.Domination (pole kernel)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {S : Finset V} {x : V}

open Far.Domination (link liftOn lookOn)
open scoped BoundedContinuousFunction

variable {f : Spin N → ℝ}

theorem given_site (hJ : ∀ x y, J x y = J y x) (hx : x ∉ S) (ξ : V → Spin N) :
    given J 0 S (fun σ => f (σ x)) ξ = mean (spins (off J (S : Set V))
      (rest J 0 S (vectors ξ))) fun σ => f (σ x) := by
  rw [given_eq_mean hJ]
  simp [splice, hx]

theorem given_site_dist (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hx : x ∉ S) (hf : Continuous f) (h1 : ∀ u, |f u| ≤ 1) {B : ℝ} (hB : ∀ z, ∑ x, J x z ≤ B)
    (ξ ξ' : V → Spin N) :
    |given J 0 S (fun σ => f (σ x)) ξ - given J 0 S (fun σ => f (σ x)) ξ'| ≤
      2 * 1 * (Real.exp (2 * (B * ∑ z ∈ S, ‖(ξ z).val - (ξ' z).val‖)) - 1) := by
  rw [given_site hJ hx, given_site hJ hx]
  refine Far.Domination.abs_mean_sub_le (Markov.continuous_spins _ _) (Markov.continuous_spins _ _)
    (hf.comp (continuous_apply x)) (fun σ => h1 _) fun η => ?_
  have h2 : spins (off J (S : Set V)) (rest J 0 S (vectors ξ)) η -
      spins (off J (S : Set V)) (rest J 0 S (vectors ξ')) η =
        ∑ y, ⟪rest J 0 S (vectors ξ) y - rest J 0 S (vectors ξ') y, (η y).val⟫_ℝ := by
    simp only [spins, action, inner_sub_left, Finset.sum_sub_distrib, vectors]
    ring
  rw [h2]
  have h3 (y : V) : |⟪rest J 0 S (vectors ξ) y - rest J 0 S (vectors ξ') y, (η y).val⟫_ℝ| ≤
      ∑ z ∈ S, J y z * ‖(ξ z).val - (ξ' z).val‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_eq_of_mem_sphere, mul_one]
    by_cases hy : y ∈ S
    · simp only [rest, hy, ite_true, sub_self, norm_zero]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hJ0 y z) (norm_nonneg _)
    · simp only [rest, hy, ite_false, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, vectors]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hJ0 y z)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => h3 y).trans ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β : ℝ} {p : Site →+ T} {B : Finset Site} {y : Site}

/-- Conditional expectation of `f` at `y`, as a function on the spins of `B`. -/
def seen (β : ℝ) (p : Site →+ T) (B : Finset Site) (y : Site) (hf : Continuous f) :
    ({x // x ∈ B} → Spin N) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun ζ => given (link β p) 0 (B.image p)
    (fun σ => f (σ (p y))) (liftOn p B ζ),
      (continuous_given _ (hf.comp (continuous_apply _))).comp (Far.Domination.continuous_liftOn p B)⟩

theorem seen_look (hf : Continuous f) (hp : Set.InjOn p (B : Set Site)) (η : T → Spin N) :
    seen β p B y hf (lookOn B (extendPeriod p η)) =
      given (link β p) 0 (B.image p) (fun σ => f (σ (p y))) η :=
  given_dependsOn _ _ fun _ ht => Far.Domination.liftOn_look hp η (Finset.mem_coe.mp ht)

theorem abs_seen_le (hf : Continuous f) (h1 : ∀ u, |f u| ≤ 1) (ζ : {x // x ∈ B} → Spin N) :
    |seen β p B y hf ζ| ≤ 1 := by
  change |given _ _ _ _ _| ≤ _
  rw [given_eq_mean Far.Domination.link_symm]
  refine abs_mean_le (Markov.continuous_spins _ _) ?_ fun _ => h1 _
  have hu : Continuous fun η : T → Spin N => f (η (p y)) := hf.comp (continuous_apply _)
  exact hu.comp ((Markov.continuous_splice (B.image p)).comp (continuous_id.prodMk continuous_const))

/-- Modulus for the readings of a spin at any volume. -/
def variation (β : ℝ) (B : Finset Site) (d : ℝ) : ℝ :=
  2 * 1 * (Real.exp (2 * (6 * β * (B.card * d))) - 1)

theorem abs_seen_sub_le (hβ : 0 ≤ β) (hy : p y ∉ B.image p) (hf : Continuous f)
    (h1 : ∀ u, |f u| ≤ 1) (ζ ζ' : {x // x ∈ B} → Spin N) :
    |seen β p B y hf ζ - seen β p B y hf ζ'| ≤ variation β B (dist ζ ζ') := by
  have h2 := given_site_dist (J := link β p) Far.Domination.link_symm (Far.Domination.link_nonneg hβ)
    hy hf h1 (fun z => (Far.Domination.sum_link z).le) (liftOn p B ζ) (liftOn p B ζ')
  refine h2.trans ?_
  unfold variation
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ (dist ζ ζ') fun z _ =>
    Far.Domination.dist_fillOn_le ζ ζ' _).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) dist_nonneg

theorem integral_seen (hf : Continuous f) (hp : Set.InjOn p (B : Set Site))
    {ψ : SpinConfiguration N → ℝ} (hψ : Continuous ψ) (hB : DependsOn ψ (B : Set Site)) :
    ∫ σ, ψ σ * seen β p B y hf (lookOn B σ) ∂(torusState N β p).toMeasure =
      ∫ σ, ψ σ * f (σ y) ∂(torusState N β p).toMeasure := by
  have hs : Continuous fun σ => seen β p B y hf (lookOn B σ) := (seen β p B y hf).continuous.comp (Far.Domination.continuous_lookOn B)
  have hf' : Continuous fun σ : SpinConfiguration N => f (σ y) := hf.comp (continuous_apply y)
  rw [Far.Domination.integral_torus (hψ.fun_mul hs),
    Far.Domination.integral_torus (hψ.fun_mul hf')]
  simp only [seen_look hf hp]
  have hg : DependsOn (fun η => ψ (extendPeriod p η)) ((B.image p : Finset T) : Set T) :=
    fun η η' h => hB fun x hx => h (p x) (Finset.mem_image_of_mem p hx)
  exact mean_mul_given (hψ.comp (continuous_extendPeriod N p)) hg (hf.comp (continuous_apply (p y)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
