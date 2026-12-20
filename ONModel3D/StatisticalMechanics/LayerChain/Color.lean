module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Residual
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
import Mathlib.Data.Fintype.EquivFin

/-! The fixed coloring of center-plane/short.md, lines 22–24. The product
argument of Critical.Replacement.packed_product is applied to an arbitrary
finite color class, using disjointness of the residual windows directly. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

theorem exists_coloring (V : Finset Site) :
    ∃ (m : ℕ) (p : Site → Fin m), 0 < m ∧
      ∀ x y, x ≠ y → p x = p y → Disjoint (move x V) (move y V) := by
  obtain ⟨k, hk⟩ := (eventually_injOn_dyadic V).exists
  let e := Fintype.equivFin (DyadicTorus k)
  refine ⟨_, e ∘ dyadicProjection k, Fintype.card_pos, ?_⟩
  intro x y hxy hp
  have hπ : dyadicProjection k x = dyadicProjection k y := e.injective hp
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp hy
  have he : x + a = y + b := hax.trans hby.symm
  have hv := congrArg (dyadicProjection k) he
  rw [map_add, map_add, hπ] at hv
  have hab := hk ha hb (add_left_cancel hv)
  rw [hab] at he
  exact hxy (add_right_cancel he)

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)} {S : Finset Site}

theorem integral_residual_prod (hg : IsGibbsState β μ) (Λ : Finset Site)
    (F : C(Pattern N S, ℝ)) (b c : ℝ) (J : Finset Site)
    (hd : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (move x (window Λ S)) (move y (window Λ S))) :
    (∫ σ, ∏ x ∈ J, (b + c * residual β Λ F (shift x σ)) ∂μ.toMeasure) = b ^ J.card := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert x J hx ih =>
    let Z := residual β Λ F
    let G (σ : SpinConfiguration N) := ∏ y ∈ J, (b + c * Z (shift y σ))
    have hc : Continuous G := continuous_finsetProd _ fun y _ =>
      continuous_const.add (continuous_const.mul (Z.continuous.comp (continuous_shift y)))
    have he (σ η) : G (fillRegion (move x Λ) σ η) = G σ := by
      refine Finset.prod_congr rfl fun y hy => ?_
      have hxy := hd x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)
        (fun he => hx (he.symm ▸ hy))
      refine congrArg (fun v => b + c * v) (residual_depends β Λ F ?_)
      intro z hz
      have hs : Λ ⊆ window Λ S := (subset_neighborhood Λ).trans Finset.subset_union_left
      have hn : y + z ∉ move x Λ := fun hm =>
        Finset.disjoint_left.mp hxy (Finset.map_subset_map.mpr hs hm) ((mem_move y z).mpr hz)
      exact dite_eq_right hn
    have hz := integral_residual_shift hg Λ F x hc he
    have hi := hc.integrable_of_hasCompactSupport (μ := μ.toMeasure) (.of_compactSpace _)
    have hi' : Integrable (fun σ => Z (shift x σ) * G σ) μ.toMeasure :=
      ((Z.continuous.comp (continuous_shift x)).mul hc).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change (∫ σ, Z (shift x σ) * G σ ∂μ.toMeasure) = 0 at hz
    simp_rw [Finset.prod_insert hx]
    change (∫ σ, (b + c * Z (shift x σ)) * G σ ∂μ.toMeasure) = _
    simp_rw [add_mul, mul_assoc]
    rw [integral_add (hi.const_mul _) (hi'.const_mul _), integral_const_mul, integral_const_mul,
      hz, mul_zero, add_zero, Finset.card_insert_of_notMem hx, pow_succ']
    exact congrArg (b * ·) (ih fun y hy z hz =>
      hd y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz))

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
