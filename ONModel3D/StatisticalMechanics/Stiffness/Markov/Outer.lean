module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Perturb
import Mathlib.Tactic

/-! The weight of the spins of a set after the integration of all other spins, and
the paths between the outer neighbors of two groups inside this set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open MeasureTheory LeeYang LayerBridge.Capacity
open Predict (openKernel)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {h : V → SpinSpace N} {S A B U : Finset V}

/-- The logarithm of the weight of the spins of `U`. -/
def outer (J : V → V → ℝ) (h : V → SpinSpace N) (U : Finset V) (σ : V → Spin N) : ℝ :=
  core J h U (vectors σ) +
    Real.log (partition (spins (off J (U : Set V)) (rest J h U (vectors σ))))

theorem integral_outer (hJ : ∀ x y, J x y = J y x) (hS : S ⊆ U) (ξ : V → Spin N)
    {g : (V → Spin N) → ℝ} (hg : Continuous g) (hd : ∀ η σ, g (splice U η σ) = g σ) :
    (∫ σ, g σ * Real.exp (spins J h (splice S σ ξ)) ∂prior V N) =
      ∫ σ, g σ * Real.exp (outer J h U (splice S σ ξ)) ∂prior V N := by
  have hc : Continuous fun σ : V → Spin N => splice S σ ξ :=
    (continuous_splice S).comp (continuous_id.prodMk continuous_const)
  rw [integral_splice U (f := fun σ => g σ * Real.exp (spins J h (splice S σ ξ)))
    (hg.mul ((continuous_spins J h).comp hc).rexp)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he (η : V → Spin N) : splice S (splice U η σ) ξ = splice U η (splice S σ ξ) := by
    funext x
    by_cases hx : x ∈ S
    · simp [splice,hx,hS hx]
    · by_cases hx' : x ∈ U <;> simp [splice,hx,hx']
  have hs (η : V → Spin N) : spins J h (splice U η (splice S σ ξ)) =
      core J h U (vectors (splice S σ ξ)) +
        spins (off J (U : Set V)) (rest J h U (vectors (splice S σ ξ))) η := action_splice hJ U η _
  simp only [hd,he,hs,Real.exp_add]
  rw [integral_const_mul,integral_const_mul,outer,Real.exp_add,
    Real.exp_log (LeeYang.partition_pos (continuous_spins _ _))]
  rfl

/-- The coupling of a site outside `U` to the sites of `A`. -/
def load (J : V → V → ℝ) (U A : Finset V) (x : V) : ℝ := if x ∈ U then 0 else ∑ z ∈ A, J x z

omit [Fintype V] in
theorem load_nonneg (hJ : ∀ x y, 0 ≤ J x y) (U A : Finset V) (x : V) : 0 ≤ load J U A x := by
  unfold load
  split_ifs
  exacts [le_rfl,Finset.sum_nonneg fun z _ => hJ x z]

/-- The paths between the neighbors of the two groups in the present field. -/
def bridge (J : V → V → ℝ) (h : V → SpinSpace N) (U A B : Finset V) (σ : V → Spin N) : ℝ :=
  ∑ x, ∑ y, load J U A x * load J U B y *
    openKernel (off J (U : Set V)) (rest J h U (vectors σ)) x y

/-- The constant of the exchange. -/
def cost (J : V → V → ℝ) (U A B : Finset V) : ℝ :=
  4 * Real.exp (4 * (∑ x, load J U A x + ∑ x, load J U B x))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
