module

public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Pi

/-! Absolutely convergent generating functions of finite occupations.
In the limit over finite sets of modes, every occupation eventually
contributes its full weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy

open Filter Finset
open scoped Topology

variable {I : Type*}

theorem finite_prod (f : I → ℕ → ℂ) (h₀ : ∀ k, f k 0 = 1)
    (hf : Summable (fun a : I →₀ ℕ => a.prod f)) (s : Finset I) :
    ∏ k ∈ s, (∑' n, f k n) = ∑' a : {a : I →₀ ℕ // a.support ⊆ s}, a.val.prod f := by
  have hv (k : I) : Summable (f k) := by
    refine (hf.comp_injective (Finsupp.single_injective k)).congr ?_
    exact fun _ => Finsupp.prod_single_index (h₀ k)
  let e : {a : I →₀ ℕ // a.support ⊆ s} ≃ (s → ℕ) :=
    (Finsupp.restrictSupportEquiv (↑s : Set I) ℕ).trans Finsupp.equivFunOnFinite
  have h := pi_prod (fun k : s => f k.val) (fun k => hv k.val)
  rw [← prod_coe_sort s (fun k => ∑' n, f k n), ← h.tsum_eq,
    ← e.tsum_eq (fun x => ∏ k : s, f k.val (x k))]
  refine tsum_congr fun a => ?_
  rw [Finsupp.prod_of_support_subset a.val a.property f (fun k _ => h₀ k)]
  exact prod_coe_sort s (fun k => f k (a.val k))

theorem euler_prod (f : I → ℕ → ℂ) (h₀ : ∀ k, f k 0 = 1)
    (hf : Summable (fun a : I →₀ ℕ => a.prod f)) :
    HasProd (fun k => ∑' n, f k n) (∑' a : I →₀ ℕ, a.prod f) := by
  let A (s : Finset I) : Set (I →₀ ℕ) := {a | a.support ⊆ s}
  let w (a : I →₀ ℕ) := a.prod f
  have h (a : I →₀ ℕ) : Tendsto (fun s => (A s).indicator w a) atTop (𝓝 (w a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop a.support] with s hs
    exact (Set.indicator_of_mem (s := A s) (a := a) hs w).symm
  have ht := tendsto_tsum_of_dominated_convergence hf.norm h
    (Eventually.of_forall fun s a => norm_indicator_le_norm_self w a)
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  exact ((finite_prod f h₀ hf s).trans (tsum_subtype (A s) w)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Energy
end
