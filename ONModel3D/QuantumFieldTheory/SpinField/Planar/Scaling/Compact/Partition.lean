module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import NonzeroQFT.AngularVolume
import Mathlib.Tactic.Linarith

/-! Partition each nonnegative test independently. Retain the tuples of
cells with pairwise disjoint closed supports. At every configuration of
distinct points this recovers the entire product for all fine enough meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (productTest productTest_apply moment_product)
open NonGaussian.Wick.Contact (Window)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {n : ℕ} {f : Fin n → RealTest} {r : ℝ}

/-- A separate finite partition of each slot, with a common radius. -/
abbrev Partition (f : Fin n → RealTest) (r : ℝ) := ∀ i, Window (f i) r

namespace Partition

variable (w : Partition f r)

def indices : Finset (Fin n → Site) := Fintype.piFinset fun i => (w i).sites

def piece (a : Fin n → Site) (i : Fin n) : RealTest := (w i).cell (a i)

theorem nonneg (a : Fin n → Site) (i : Fin n) (x : Point 2) : 0 ≤ w.piece a i x :=
  (w i).nonneg (a i) x

theorem compact (a : Fin n → Site) (i : Fin n) : HasCompactSupport ⇑(w.piece a i) :=
  (w i).compact (a i)

def separated (a : Fin n → Site) : Prop :=
  Pairwise fun i j => Disjoint (tsupport ⇑(w.piece a i)) (tsupport ⇑(w.piece a j))

open Classical

def retained : Finset (Fin n → Site) := w.indices.filter w.separated

theorem retained_subset : w.retained ⊆ w.indices := Finset.filter_subset _ _

theorem separated_of_mem {a : Fin n → Site} (ha : a ∈ w.retained) :
    w.separated a := (Finset.mem_filter.mp ha).2

theorem sum_product (x : Config 2 n) :
    (∑ a ∈ w.indices, ∏ i, w.piece a i (x i)) = ∏ i, f i (x i) := by
  unfold piece
  rw [indices, ← Finset.prod_univ_sum (fun i => (w i).sites)
    (fun i k => (w i).cell k (x i))]
  exact Finset.prod_congr rfl fun i _ => (w i).sum_apply_eq (x i)

theorem sum_moment {μ : FieldLaw 2} {M : MomentFamily 2} (hm : RepresentsMoments μ M)
    (l : Fin n → Fin 2) :
    (∑ a ∈ w.indices, mixedMoment μ (fun i => componentTest (l i) (w.piece a i))) =
      mixedMoment μ (fun i => componentTest (l i) (f i)) := by
  have he : ∑ a ∈ w.indices, productTest (w.piece a) = productTest f := by
    apply SchwartzMap.ext
    intro x
    simp only [sum_apply, productTest_apply, ← Complex.ofReal_sum, w.sum_product]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← moment_product hm l]
  rw [← map_sum, he]

/-- The retained part of the product test. -/
def cut (x : Config 2 n) : ℝ := ∑ a ∈ w.retained, ∏ i, w.piece a i (x i)

theorem cut_nonneg (x : Config 2 n) : 0 ≤ w.cut x :=
  Finset.sum_nonneg fun a _ => Finset.prod_nonneg fun i _ => w.nonneg a i (x i)

theorem cut_le (x : Config 2 n) : w.cut x ≤ ∏ i, f i (x i) := by
  rw [← w.sum_product x]
  exact Finset.sum_le_sum_of_subset_of_nonneg w.retained_subset fun a _ _ =>
    Finset.prod_nonneg fun i _ => w.nonneg a i (x i)

private theorem disjoint_of_far {x : Config 2 n}
    (hx : ∀ i j, i ≠ j → 4 * r < dist (x i) (x j))
    {a : Fin n → Site} (ha : (∏ i, w.piece a i (x i)) ≠ 0) : w.separated a := by
  have h (i : Fin n) (y : Point 2) (hy : y ∈ tsupport ⇑(w.piece a i)) :
      dist (x i) y ≤ 2 * r := by
    have hi : w.piece a i (x i) ≠ 0 := fun he => ha (Finset.prod_eq_zero (Finset.mem_univ i) he)
    rw [two_mul]
    exact (dist_triangle_right _ _ ((w i).center (a i))).trans (add_le_add
      (Metric.mem_closedBall.mp ((w i).support _ (subset_tsupport _ hi)))
      (Metric.mem_closedBall.mp ((w i).support _ hy)))
  intro i j hij
  refine Set.disjoint_left.mpr fun y hi hj => ?_
  exact (hx i j hij).not_ge ((dist_triangle_right _ _ y).trans (by linarith [h i y hi, h j y hj]))

theorem cut_eq {x : Config 2 n} (hx : ∀ i j, i ≠ j → 4 * r < dist (x i) (x j)) :
    w.cut x = ∏ i, f i (x i) := by
  rw [← w.sum_product x]
  refine Finset.sum_subset w.retained_subset ?_
  intro a ha hn
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨ha, w.disjoint_of_far hx h⟩)

theorem cut_tendsto {R : ℕ → ℝ} (hr : Tendsto R atTop (𝓝 0))
    (p : ∀ k, Partition f (R k)) :
    ∀ᵐ x : Config 2 n ∂volume,
      Tendsto (fun k => (p k).cut x) atTop (𝓝 (∏ i, f i (x i))) := by
  filter_upwards [ae_injective_config n] with x hx
  have ht : Tendsto (fun k => 4 * R k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul 4
  have hd : ∀ᶠ k in atTop, ∀ i j, i ≠ j → 4 * R k < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (ht.eventually_lt_const (dist_pos.mpr (hx.ne hij))).mono fun _ hk _ => hk
  exact tendsto_const_nhds.congr' (hd.mono fun k hk => ((p k).cut_eq hk).symm)

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
end
