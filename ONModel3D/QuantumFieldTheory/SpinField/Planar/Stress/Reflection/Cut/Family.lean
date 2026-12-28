module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Pin

/-!
# A disjoint family of free subgraphs of a finite lattice

For each retained component D, S is the observed set and T is its
interface. Interior sites can only see other sites of D, or the
exterior of the ambient free volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {K : Type} [Fintype K] {Ω : Finset Site} {D S T : K → Finset Site}

def unionOf (D : K → Finset Site) := Finset.univ.biUnion D

@[simp] theorem mem_unionOf {x : Site} : x ∈ unionOf D ↔ ∃ k, x ∈ D k := by
  simp [unionOf]

structure Family (Ω : Finset Site) (D S T : K → Finset Site) : Prop where
  contains : ∀ k, D k ⊆ Ω
  separated : Pairwise (fun k l => Disjoint (D k) (D l))
  observed : ∀ k, S k ⊆ D k
  boundary : ∀ k, T k ⊆ D k
  disjoint : ∀ k, Disjoint (S k) (T k)
  inside : ∀ k, neighborhood (D k \ T k) ∩ Ω ⊆ D k

def retained (β : ℝ) (Ω : Finset Site) (D : K → Finset Site) (e : ↥(incidentBonds Ω)) : ℝ :=
  ∑ k, XY.freeCoupling β (D k) Ω e

theorem retained_weight (β : ℝ) (o : ↥Ω) (D : K → Finset Site) :
    graphWeight (first o) (last o) (retained β Ω D) =
      fun z => ∏ k, induced β o (D k) z := by
  funext z
  simp only [induced, graphWeight, retained, Finset.sum_mul]
  rw [Finset.sum_comm, Real.exp_sum]

namespace Family

variable (H : Family Ω D S T)
include H

omit [Fintype K] in
theorem unique {i j : K} {x : Site} (hi : x ∈ D i) (hj : x ∈ D j) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (H.separated hne) hi hj

theorem inter {A : K → Finset Site} (ha : ∀ k, A k ⊆ D k) (k : K) :
    unionOf A ∩ D k = A k := by
  ext x
  constructor
  · intro hx
    obtain ⟨hu, hd⟩ := Finset.mem_inter.mp hx
    obtain ⟨i, hi⟩ := mem_unionOf.mp hu
    exact H.unique (ha i hi) hd ▸ hi
  · intro hx
    exact Finset.mem_inter.mpr ⟨mem_unionOf.mpr ⟨k, hx⟩, ha k hx⟩

theorem observation_subset : unionOf S ⊆ unionOf D \ unionOf T := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_unionOf.mp hx
  refine Finset.mem_sdiff.mpr ⟨mem_unionOf.mpr ⟨i, H.observed i hi⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_unionOf.mp h
  exact Finset.disjoint_left.mp (H.disjoint i) hi
    ((H.unique (H.boundary j hj) (H.observed i hi)) ▸ hj)

theorem retained_eq (β : ℝ) (e : ↥(incidentBonds Ω)) {k : K}
    (he : e.val.1 ∈ D k) :
    retained β Ω D e = XY.freeCoupling β (D k) Ω e := by
  refine Finset.sum_eq_single k ?_ (fun h => (h (Finset.mem_univ _)).elim)
  intro i _ hne
  exact ite_eq_right fun h => hne (H.unique h.1 he)

theorem retained_le {β : ℝ} (hβ : 0 ≤ β) :
    retained β Ω D ≤ XY.freeCoupling β Ω Ω := by
  intro e
  by_cases he : retained β Ω D e = 0
  · exact he.trans_le (XY.freeCoupling_nonneg hβ Ω Ω e)
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h₀ : e.val.1 ∈ D i ∧ target e.val ∈ D i := of_not_not fun h => hi (ite_eq_right h)
  rw [H.retained_eq β e h₀.1]
  exact XY.freeCoupling_le hβ le_rfl (H.contains i) e

theorem retained_mem {β : ℝ} (o : ↥Ω) (e : ↥(incidentBonds Ω))
    (he : retained β Ω D e ≠ 0) :
    let U := region Ω (unionOf D \ unionOf T) ∪ region Ω (unionOf T)
    first o e ∈ U ∧ last o e ∈ U := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hs : region Ω (D i) ⊆ region Ω (unionOf D \ unionOf T) ∪ region Ω (unionOf T) := by
    intro a ha
    have hm : a.val ∈ unionOf D := mem_unionOf.mpr ⟨i, mem_region.mp ha⟩
    by_cases ht : a.val ∈ unionOf T <;> simp [ht, hm]
  obtain ⟨hx, hy⟩ := endpoints (H.contains i) hi o
  exact ⟨hs hx, hs hy⟩

theorem retained_incident {β : ℝ} (hβ : 0 ≤ β) (o : ↥Ω) (e : ↥(incidentBonds Ω))
    (he : first o e ∈ region Ω (unionOf D \ unionOf T) ∨
      last o e ∈ region Ω (unionOf D \ unionOf T)) :
    retained β Ω D e = XY.freeCoupling β Ω Ω e := by
  by_cases h : e.val.1 ∈ Ω ∧ target e.val ∈ Ω
  · simp only [first, last, index, mem_region, dite_eq_left h.1, dite_eq_left h.2] at he
    have hx : ∃ k, e.val ∈ incidentBonds (D k \ T k) := by
      rcases he with he | he
      · obtain ⟨i, hi⟩ := mem_unionOf.mp (Finset.mem_sdiff.mp he).1
        exact ⟨i, mem_incident.mpr (.inl (Finset.mem_sdiff.mpr ⟨hi, fun h₀ =>
          (Finset.mem_sdiff.mp he).2 (mem_unionOf.mpr ⟨i, h₀⟩)⟩))⟩
      · obtain ⟨i, hi⟩ := mem_unionOf.mp (Finset.mem_sdiff.mp he).1
        exact ⟨i, mem_incident.mpr (.inr (Finset.mem_sdiff.mpr ⟨hi, fun h₀ =>
          (Finset.mem_sdiff.mp he).2 (mem_unionOf.mpr ⟨i, h₀⟩)⟩))⟩
    obtain ⟨i, hi⟩ := hx
    have ha := H.inside i (Finset.mem_inter.mpr ⟨(endpoints_mem hi).1, h.1⟩)
    have hb := H.inside i (Finset.mem_inter.mpr ⟨(endpoints_mem hi).2, h.2⟩)
    rw [H.retained_eq β e ha, XY.freeCoupling, XY.freeCoupling, ite_eq_left ⟨ha, hb⟩, ite_eq_left h]
  · apply le_antisymm (H.retained_le hβ e)
    rw [XY.freeCoupling, ite_eq_right h]
    exact Finset.sum_nonneg fun _ _ => XY.freeCoupling_nonneg hβ _ _ _

theorem separates {β : ℝ} (hβ : 0 ≤ β) (o : ↥Ω) :
    Separates (first o) (last o) (XY.freeCoupling β Ω Ω) (retained β Ω D)
      (region Ω (unionOf S)) (region Ω (unionOf D \ unionOf T)) (region Ω (unionOf T)) :=
  ⟨region_mono H.observation_subset,
    region_disjoint (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy), fun e =>
      Finset.sum_nonneg fun _ _ => XY.freeCoupling_nonneg hβ _ _ e,
    H.retained_le hβ, H.retained_mem o, H.retained_incident hβ o⟩

theorem region_observation (k : K) :
    region Ω (unionOf S) ∩ region Ω (D k) = region Ω (S k) := by
  rw [← region_inter, H.inter H.observed]

theorem region_boundary (k : K) :
    region Ω (unionOf T) ∩ region Ω (D k) = region Ω (T k) := by
  rw [← region_inter, H.inter H.boundary]

/-- A product of nonnegative local tests costs the product of the true
pinning factors on the retained components. -/
theorem estimate {β : ℝ} (hβ : 0 ≤ β) (o : ↥Ω) {C : K → ℝ}
    (hC : ∀ k, 0 < C k) (hc : ∀ k, Cost β (D k) (S k) (T k) (C k))
    {F : K → Observable} (hf : ∀ k, Continuous (F k)) (hp : ∀ k σ, 0 ≤ F k σ)
    (hd : ∀ k, DependsOn (F k) (S k : Set Site)) :
    (∫ σ, ∏ k, F k σ ∂(volumeLaw β Ω 0 (exterior 0)).toMeasure) ≤
      (∏ k, C k) * ∏ k, ∫ σ, F k σ ∂(volumeLaw β (D k) 0 (exterior 0)).toMeasure := by
  have hd' (k : K) : DependsOn (F k) (D k : Set Site) :=
    (hd k).mono (Finset.coe_subset.mpr (H.observed k))
  have hd₀ : DependsOn (fun σ => ∏ k, F k σ) (Ω : Set Site) :=
    fun _ _ hu => Finset.prod_congr rfl fun k _ =>
      hd' k fun x hx => hu x (H.contains k hx)
  have he := product_upper (H.separates hβ o)
    (D := fun k => region Ω (D k)) (W := fun k => induced β o (D k))
    (F := fun k => sample Ω (F k))
    (fun _ _ hij => region_disjoint (H.separated hij))
    (fun _ => continuous_graphWeight _ _ _) (fun _ => graphWeight_pos _ _ _)
    (fun k => induced_depends β o (H.contains k)) (retained_weight β o D) hC
    (fun k => by rw [H.region_observation, H.region_boundary]; exact
      (hc k).pinBound o (H.contains k))
    (fun k => continuous_sample (hf k)) (fun k _ => hp k _)
    (fun k => by
      rw [H.region_observation]
      exact sample_depends ((H.observed k).trans (H.contains k)) (hd k))
  rw [← average_induced β o (Finset.Subset.refl Ω)
    (continuous_finsetProd Finset.univ fun k _ => hf k) hd₀]
  exact he.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun k _ =>
    average_induced β o (H.contains k) (hf k) (hd' k)))

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
