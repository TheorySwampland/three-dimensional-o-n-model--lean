module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall

/-! # Joint pinning on separated subvolumes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

namespace Field

variable {Ω S T : Finset Site} {s : ℕ} {c : Site}

theorem wall_subset (s : ℕ) (c : Site) : wall s c ⊆ outer s c :=
  Finset.map_subset_map.mpr Finset.sdiff_subset

theorem core_subset (h : S ⊆ move c (box s)) : S ⊆ outer s c :=
  h.trans (Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)))

theorem core_disjoint (hs : 1 ≤ s) (h : S ⊆ move c (box s)) : Disjoint S (wall s c) := by
  apply Disjoint.mono_left h
  exact (Finset.disjoint_map _).mpr (Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 (Critical.Cut.box_subset (by omega) hx))

variable {K : Type} [Fintype K] {r : K → ℕ} {d : K → Site}
    {A : K → Finset Site}

omit [Fintype K] in
theorem family (hs : ∀ k, 1 ≤ r k) (h : ∀ k, A k ⊆ move (d k) (box (r k)))
    (hd : Pairwise fun k l => Disjoint (outer (r k) (d k)) (outer (r l) (d l)))
    (hΩ : ∀ k, outer (r k) (d k) ⊆ Ω) :
    Family Ω (fun k => outer (r k) (d k)) A (fun k => wall (r k) (d k)) :=
  ⟨hΩ, hd, fun k => core_subset (h k), fun k => wall_subset _ _,
    fun k => core_disjoint (hs k) (h k), fun k => Finset.inter_subset_left.trans
      (moved_inside _ (by have := hs k; omega))⟩

/-- Conditioning on all walls separates the inner pinning problems.
Angles need only be constant within each core. -/
theorem sample_prod_eq_given
    (hf : Family Ω (fun k => outer (r k) (d k)) A (fun k => wall (r k) (d k)))
    (o : ↥Ω) (t : K → Circle) (a : ↥Ω → Circle)
    (ha : ∀ k, ∀ i ∈ region Ω (A k), a i = t k) :
    sample Ω (fun σ => ∏ k, raw (r k) (d k) (A k) (t k) σ) =
      given (region Ω (unionOf A)) (region Ω (unionOf fun k => wall (r k) (d k))) (W Ω) a := by
  let D := fun k => outer (r k) (d k)
  have hx := hf.separates NonGaussian.Threshold.betaChi_pos.le o
  funext b
  rw [W_eq_induced o, induced,
    given_graph _ _ hx.observed hx.disjoint _ _ hx.inside hx.outside,
    retained_weight]
  rw [given_product (D := fun k => region Ω (D k)) (G := fun k => induced betaChi o (D k))
    (fun _ _ hij => region_disjoint (hf.separated hij))
    (fun _ => continuous_graphWeight _ _ _) (fun k => induced_depends betaChi o (hf.contains k))
    hf.region_observation hf.region_boundary t a b ha]
  change (∏ k, sample Ω (raw (r k) (d k) (A k) (t k)) b) = _
  refine Finset.prod_congr rfl fun k _ => ?_
  exact congrFun (sample_raw o (hf.contains k) (A k) (t k)) b

theorem integral_raw_prod
    (hf : Family Ω (fun k => outer (r k) (d k)) A (fun k => wall (r k) (d k)))
    (o : ↥Ω) (t : K → Circle) (a : ↥Ω → Circle)
    (ha : ∀ k, ∀ i ∈ region Ω (A k), a i = t k) :
    (∫ σ, ∏ k, raw (r k) (d k) (A k) (t k) σ
      ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure) =
    marginal (region Ω (unionOf A)) (W Ω) a := by
  have hp : DependsOn (fun σ => ∏ k, raw (r k) (d k) (A k) (t k) σ) (Ω : Set Site) := by
    intro σ τ he
    refine Finset.prod_congr rfl fun k _ => ?_
    have he' : ∀ x ∈ (wall (r k) (d k) : Set Site), σ x = τ x :=
      fun x hx => he x (hf.contains k (wall_subset _ _ hx))
    unfold raw
    rw [mass_depends _ (A k) _ _ he', mass_depends _ ∅ _ _ he']
  rw [← average_induced betaChi o (Finset.Subset.refl Ω)
    (continuous_finsetProd _ fun k _ => continuous_raw _ _ _ _) hp,
    ← W_eq_induced, sample_prod_eq_given hf o t a ha]
  have hx := hf.separates NonGaussian.Threshold.betaChi_pos.le o
  exact average_given (hx.disjoint.mono_left hx.observed) (continuous_W Ω) (W_pos Ω) _

end Field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
