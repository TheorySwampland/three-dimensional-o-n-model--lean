module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Growth
public import NonzeroQFT.JointMeasureRiemann

/-!
# A bond against a product of windows in the scaling limit

The product is expanded into sites. The correlations converge uniformly
on the compact set of the windows, and the remaining sum is a Riemann
sum of the limit kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Current.Lattice.Bound (IsLimit)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (mass)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {α : ℕ → Spacing} {G : Mixed} {b : Spacing} {i : Fin 3} {n : ℕ}
    {g : Block} {q : Point 2}

/-- One bond in physical units against a product of windows. -/
def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (b : Spacing) (g : Block) (i : Fin 3) (p : Site) : ℝ :=
  ∫ σ, b.val⁻¹ ^ 2 * Current.bond betaChi i p σ * g.value (sampled z S b σ) ∂ν.toMeasure

/-- The sites of all windows of a product. -/
def sites (hg : g.compact) (b : Spacing) : Finset (Fin g.n → Site) :=
  Fintype.piFinset fun j => (location_finite (hg j) b).toFinset

theorem reading_expand (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (hg : g.compact) (i : Fin 3) (p : Site) :
    reading ν S z b g i p = ∑ x ∈ sites hg b, (b.val ^ (g.n * 3) * mass g.f (location b ∘ x)) *
      latticeCorrelation ν (observable z) b (single_label i g.l) (Fin.cons p x) := by
  have hv (σ : SpinConfiguration 2) : g.value (sampled z S b σ) =
      ∑ x ∈ sites hg b, (b.val ^ (g.n * 3) * mass g.f (location b ∘ x)) *
        ((z b).val ^ g.n * ∏ j, (σ (x j)).val (g.l j)) := by
    change ∏ j, sampled z S b σ (componentTest (g.l j) (g.f j)) = _
    refine (Finset.prod_congr rfl fun j _ =>
      sampled_component hS z b (g.l j) (hg j) σ).trans ?_
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.prod_mul_distrib, Fin.prod_const, mass, Function.comp_apply]
    rw [mul_comm g.n 3, pow_mul]
  have hc (x : Fin g.n → Site) : Integrable (fun σ : SpinConfiguration 2 =>
      Current.bond betaChi i p σ * ∏ j, (σ (x j)).val (g.l j)) ν.toMeasure := by
    have hw (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val := by
      have h : Continuous fun σ : SpinConfiguration 2 => σ x := continuous_apply x
      exact continuous_subtypeVal.comp h
    have hs (j : Fin 2) (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hw x)
    exact ((bond_continuous i p).mul (continuous_finsetProd _ fun j _ =>
      hs (g.l j) (x j))).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold reading
  simp only [hv, Finset.mul_sum]
  have he (σ : SpinConfiguration 2) (x : Fin g.n → Site) :
      b.val⁻¹ ^ 2 * Current.bond betaChi i p σ * ((b.val ^ (g.n * 3) * mass g.f (location b ∘ x)) *
        ((z b).val ^ g.n * ∏ j, (σ (x j)).val (g.l j))) =
      (b.val ^ (g.n * 3) * mass g.f (location b ∘ x)) * (b.val⁻¹ ^ 2 * (z b).val ^ g.n) *
        (Current.bond betaChi i p σ * ∏ j, (σ (x j)).val (g.l j)) := by ring
  simp only [he]
  rw [integral_finsetSum _ fun x _ => (hc x).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, correlation_single, mul_assoc]
  rfl

theorem mass_zero (hg : g.compact) {x : Fin g.n → Site} (hx : x ∉ sites hg b) :
    mass g.f (location b ∘ x) = 0 := by
  simp only [sites, Fintype.mem_piFinset, Set.Finite.mem_toFinset, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)

theorem mass_support (hg : g.compact) : HasCompactSupport (mass g.f) := by
  refine HasCompactSupport.intro (isCompact_pi_infinite (s := fun j => tsupport ⇑(g.f j)) hg)
    fun y hy => ?_
  simp only [Set.mem_ofPred_eq, not_forall] at hy
  obtain ⟨j, hj⟩ := hy
  exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)

/-- Riemann sums over the sites of the windows. -/
theorem sites_tendsto (hg : g.compact) (hα : Vanishing α) {F : Config 2 g.n → ℝ}
    (hF : Continuous F) (hz : ∀ y, mass g.f y = 0 → F y = 0) :
    Tendsto (fun k => ∑ x ∈ sites hg (α k), (α k).val ^ (g.n * 3) * F (location (α k) ∘ x)) atTop
      (𝓝 (∫ y, F y)) := by
  have hc : HasCompactSupport F := (mass_support hg).mono fun y hy h => hy (hz y h)
  have h := ConstructiveQFT.Model.Ising3D.ScalingLimit.tendsto_product_lattice_riemann_sum
    (a := fun k => (α k).val) hα (.of_forall fun k => (α k).property) hF hc
  refine h.congr fun k => ?_
  simp only [Fintype.card_fin]
  exact tsum_eq_sum fun x hx => by
    have h₀ := hz _ (mass_zero hg hx)
    change _ * F (location (α k) ∘ x) = 0
    rw [h₀, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
