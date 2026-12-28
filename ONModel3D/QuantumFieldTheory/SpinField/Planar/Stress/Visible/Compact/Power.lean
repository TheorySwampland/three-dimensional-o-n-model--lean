module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Radii

/-!
# The separated power bound for mixed source words

The exponent, prediction constant and admissible radius range belong
to the individual label. Only the cut cost is shared. In particular,
a source may occur repeatedly at different radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff


namespace PointSource

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ} {m : ℕ}
    {ι : Type} {V : ι → PointSource n} {p : ι → ℝ}

variable {A R : ι → ℝ} {H : Collection ι} {C : ℝ}

theorem fraction_limit (hn : Tendsto n atTop atTop) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun j => (mesh (n j)).val * (⌊u * n j⌋₊ : ℝ)) atTop (𝓝 u) := by
  have h : Tendsto (fun j => (⌊u * n j⌋₊ : ℝ) / n j) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  refine h.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  rw [mesh_val hj, inv_mul_eq_div]

/-- A power estimate on the indicated interval of positive physical radii. -/
def Power (V : PointSource n) (p A R : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u < R → ∀ᶠ j in atTop,
    prediction (V.X j) ⌊u * n j⌋₊ ≤ A * u ^ (-p)

theorem Power.degree {U : PointSource n} {b B r : ℝ} (h : U.Power b B r)
    (hB : 0 < B) (hr : 0 < r) : U.Degree b := by
  refine ⟨B, hB, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with u hu
  exact h u hu.1 hu.2

theorem Degree.power {U : PointSource n} {b : ℝ} (h : U.Degree b) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ U.Power b B r := by
  obtain ⟨B, hB, hb⟩ := h
  obtain ⟨r, hr, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  exact ⟨B, r, hB, hr, fun _ hu hu' => he ⟨hu, hu'⟩⟩

theorem Power.along {U : PointSource n} {b B r : ℝ} (h : U.Power b B r)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : (U.along hφ).Power b B r :=
  fun u hu hu' => hφ.eventually (h u hu hu')

theorem Joint.tendsto (h : Joint ν V H) (l : Fin m → ι)
    {x : ℕ → Fin m → Site} {y : Config 2 m} (hy : Function.Injective y)
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => reading ν V l j (x j)) atTop (𝓝 (H m l y)) := by
  have ht := h.converges tendsto_id l [] x y hy hx
  rw [one_mul] at ht
  exact ht

/-- Formula (3), with independent radii for all occurrences of all labels. -/
theorem Joint.power (h : Joint ν V H) (hc : Compact.ProductControl ν C) (hC : 0 < C)
    (hn : Tendsto n atTop atTop) (hp : ∀ i, (V i).Power (p i) (A i) (R i))
    (l : Fin m → ι) {r : Fin m → ℝ} {y : Config 2 m}
    (hr : ∀ i, 0 < r i) (hr' : ∀ i, r i < R (l i))
    (hsep : Pairwise fun i j => 10 * (r i + r j) < dist (y i) (y j)) :
    |H m l y| ≤ C ^ m * ∏ i, A (l i) * r i ^ (-p (l i)) := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hy : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hd : 10 * (r i + r j) < dist (y i) (y j) := hsep hne
    rw [hij, dist_self] at hd
    exact hd.not_ge (by have := hr i; have := hr j; positivity)
  let x := fun j => Stencil.site (mesh (n j)) ∘ y
  let q := fun j i => ⌊r i * n j⌋₊
  let X := fun j i => (V (l i)).X j
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y) :=
    Compact.representatives ha y
  refine hc.limit (q := q) (X := X) (x := x) hC ha hr hsep hx
    (fun i => fraction_limit hn (hr i))
    (.of_forall fun j i => (V (l i)).bounded j) ?_ ?_ (h.tendsto l hy hx)
  · refine eventually_all.mpr fun i => ?_
    filter_upwards [(V (l i)).support_fraction (hr i)] with j hj
    exact ((V (l i)).support j).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hj))
  exact eventually_all.mpr fun i => hp (l i) _ (hr i) (hr' i)

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
