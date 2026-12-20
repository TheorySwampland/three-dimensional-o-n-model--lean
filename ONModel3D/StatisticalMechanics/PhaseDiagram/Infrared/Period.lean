module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.FieldBound

/-! Periodization of a finitely supported vector source. The pairing with a
periodic field only uses the sum on each fibre of the quotient map. The energy
agrees with the lattice cost once the quotient separates the two supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory StatMech.FrontierA
open scoped InnerProductSpace

variable {N : ℕ+} {k : ℕ} {β : ℝ}

def periodize (k : ℕ) (g : Source N) : DyadicTorus k →₀ SpinSpace N :=
  g.mapDomain (dyadicProjection k)

def periodFields (k : ℕ) (g : Source N) : Periodic.Fields N k :=
  fun j y => periodize k g y j

theorem sum_norm_periodize_le (k : ℕ) (f : Source N) :
    (∑ y, ‖periodize k f y‖) ≤ ∑ x ∈ f.support, ‖f x‖ := by
  simp only [periodize, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Finsupp.single_apply, apply_ite norm]

theorem sum_norm_sq_periodize_of_injOn (f : Source N)
    (hi : Set.InjOn (dyadicProjection k) (f.support : Set Site)) :
    ∑ y, ‖periodize k f y‖ ^ 2 = ∑ x ∈ f.support, ‖f x‖ ^ 2 := by
  rw [← Finsupp.sum_fintype (periodize k f) (fun _ v => ‖v‖ ^ 2) (by simp)]
  rw [periodize, Finsupp.sum, Finsupp.mapDomain_support_of_injOn f hi, Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finsupp.mapDomain_apply' _ f (Set.Subset.refl _) hi hx]

theorem pair_periodize (k : ℕ) (f : Source N) (u : DyadicTorus k → SpinSpace N) :
    pair f (fun x => u (dyadicProjection k x)) =
      ∑ y, ⟪periodize k f y,u y⟫_ℝ := by
  rw [← Finsupp.sum_fintype (periodize k f) (fun y v => ⟪v,u y⟫_ℝ)
    (fun _ => inner_zero_left _)]
  unfold periodize pair
  rw [Finsupp.sum_mapDomain_index (h := fun y v => ⟪v,u y⟫_ℝ) (fun _ => inner_zero_left _)
    (fun _ _ _ => inner_add_left _ _ _)]

theorem periodize_relocate (a : Site) (g : Source N) (y : DyadicTorus k) :
    periodize k (relocate a g) y = periodize k g (y - dyadicProjection k a) := by
  have hr : relocate a g = g.mapDomain (Equiv.addLeft a) := by
    exact Finsupp.ext fun x => (Finsupp.mapDomain_equiv_apply g x).symm
  have he : dyadicProjection k ∘ Equiv.addLeft a =
      Equiv.addLeft (dyadicProjection k a) ∘ dyadicProjection k := by
    funext x
    exact map_add _ _ _
  unfold periodize
  rw [hr, ← Finsupp.mapDomain_comp, he, Finsupp.mapDomain_comp, Finsupp.mapDomain_equiv_apply]
  change g.mapDomain (dyadicProjection k) (-dyadicProjection k a + y) = _
  rw [add_comm _ y, sub_eq_add_neg]

theorem periodize_laplace (g : Source N) (y : DyadicTorus k) :
    periodize k (laplace g) y =
      ∑ i : Fin 3, ((periodize k g y - periodize k g (y + isingTorusStep i)) +
        (periodize k g y - periodize k g (y - isingTorusStep i))) := by
  have hs (i : Fin 3) : dyadicProjection k (step i) = isingTorusStep i :=
    dyadicProjection_step k i
  have hr (a : Site) : (relocate a g).mapDomain (dyadicProjection k) y =
      g.mapDomain (dyadicProjection k) (y - dyadicProjection k a) := periodize_relocate a g y
  simp only [periodize, laplace, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_add,
    Finsupp.mapDomain_sub, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.sub_apply, hr,
    map_neg, hs, sub_neg_eq_add]

/-- Summing by parts on the torus gives both neighbours with no extra factor. -/
theorem torus_dirichlet_laplace (v u : DyadicTorus k → ℝ) :
    isingTorusDirichletBilinear v u =
      ∑ y, ∑ i : Fin 3, ((v y - v (y + isingTorusStep i)) +
        (v y - v (y - isingTorusStep i))) * u y := by
  unfold isingTorusDirichletBilinear
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let a : DyadicTorus k := isingTorusStep i
  have h : ∑ y, (v y - v (y + a)) * u (y + a) = ∑ y, (v (y - a) - v y) * u y := by
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight a) (fun y => (v (y - a) - v y) * u y)
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [a]
  ring

theorem pair_laplace_period (g : Source N) (u : DyadicTorus k → SpinSpace N) :
    pair (laplace g) (fun x => u (dyadicProjection k x)) =
      ∑ j, isingTorusDirichletBilinear (periodFields k g j) (fun y => u y j) := by
  rw [pair_periodize]
  simp only [periodize_laplace, sum_inner, PiLp.inner_apply, Real.inner_apply, PiLp.add_apply,
    PiLp.sub_apply, torus_dirichlet_laplace, periodFields]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]

theorem couple_laplace_period (g : Source N) (η : Periodic.Config N k) :
    couple (laplace g) (extendPeriod (dyadicProjection k) η) =
      Periodic.pairing (periodFields k g) η :=
  pair_laplace_period g (fun y => (η y).val)

theorem period_energy_eq_cost_of_injOn (g : Source N)
    (hi : Set.InjOn (dyadicProjection k) (↑(g.support ∪ (laplace g).support) : Set Site)) :
    Periodic.energy (periodFields k g) = cost g := by
  refine (pair_laplace_period g (periodize k g)).symm.trans ?_
  unfold cost pair
  apply Finsupp.sum_congr
  intro x hx
  dsimp only [periodize]
  rw [Finsupp.mapDomain_apply' _ g (fun _ ha => Finset.mem_union_left _ ha)
    hi (Finset.mem_union_right _ hx)]

theorem cost_nonneg (g : Source N) : 0 ≤ cost g := by
  obtain ⟨k,hk⟩ := (eventually_injOn_dyadic (g.support ∪ (laplace g).support)).exists
  rw [← period_energy_eq_cost_of_injOn g hk]
  exact Periodic.energy_nonneg _

theorem periodic_exponential_bound_of_injOn (g : Source N) (hβ : 0 < β) (t : ℝ)
    (hi : Set.InjOn (dyadicProjection k) (↑(g.support ∪ (laplace g).support) : Set Site)) :
    (∫ σ, Real.exp (t * couple (laplace g) σ) ∂(torusState N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (t^2 * (cost g / β) / 2) := by
  rw [torusState, integral_periodLaw _ _ (F := fun σ => Real.exp (t * couple (laplace g) σ))
    (continuous_const.mul (continuous_couple _)).rexp, ← period_energy_eq_cost_of_injOn g hi]
  simp only [couple_laplace_period]
  exact Periodic.exponential_bound hβ _ t

theorem periodic_exponential_bound (g : Source N) (hβ : 0 < β) (t : ℝ) :
    ∀ᶠ k in atTop,
      (∫ σ, Real.exp (t * couple (laplace g) σ) ∂(torusState N β (dyadicProjection k)).toMeasure) ≤
        Real.exp (t^2 * (cost g / β) / 2) := by
  filter_upwards [eventually_injOn_dyadic (g.support ∪ (laplace g).support)] with k hk
  exact periodic_exponential_bound_of_injOn g hβ t hk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
