module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Measure

/-! The two exterior families in their physical coordinates.
On the annulus their common enlargement is 32. The support condition
holds pointwise for every magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space magnify continuous_magnify magnify_injective)
open Stress.Geometry

variable {ι κ : Type} {G : ScalarStressKernel 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing} {n : ℕ}
    {a : Block} {A : Table ι} {B : Table κ}

namespace Block

def weight (a : Block) (y : Config 2 a.n) : ℝ := ∏ i, a.f i (y i)

def region (a : Block) : Set (Config 2 a.n) := {y | ∀ i, y i ∈ tsupport ⇑(a.f i)}

theorem continuous_weight (a : Block) : Continuous a.weight :=
  continuous_finsetProd _ fun i _ => (a.f i).continuous.comp (continuous_apply i)

theorem compact_region (ha : a.compact) : IsCompact a.region :=
  isCompact_pi_infinite (s := fun i => tsupport ⇑(a.f i)) ha

theorem support_weight (ha : a.compact) : tsupport a.weight ⊆ a.region := by
  refine closure_minimal ?_ (compact_region ha).isClosed
  intro y hy i
  exact subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy) i (Finset.mem_univ _)))

theorem compact_weight (ha : a.compact) : HasCompactSupport a.weight :=
  (compact_region ha).of_isClosed_subset (isClosed_tsupport _) (support_weight ha)

theorem InRegion.distinct {S : Set (Point 2)} (ha : a.InRegion S)
    {y : Config 2 a.n} (hy : y ∈ a.region) : Function.Injective y := by
  intro i j he
  by_contra hn
  exact Set.disjoint_left.mp (ha.separate hn) (hy i) (he.symm ▸ hy j)

end Block

namespace Table

def sources (Δ : ℝ) (r : Spacing) (A : Table ι) (B : Table κ) : Table (ι × κ) :=
  (A.approx Δ r 0).join ((B.approx Δ r 0).invert Δ)

theorem sources_region (ha : A.valid) (hb : B.valid) (Δ : ℝ) (hr : r.val ≤ 1/32) :
    (sources Δ r A B).InRegion (punctured 0 r ∪ exterior) := by
  refine (ha.punctured Δ r 0).join (hb.infinity Δ (small_le hr)) ?_
  exact Set.disjoint_left.mpr fun z hz he =>
    (punctured_inside hr (by simp [radius]) hz).not_gt he

theorem sources_distinct (ha : A.valid) (hb : B.valid) (Δ : ℝ) (hr : r.val ≤ 1/32)
    (k : ι × κ) {y : Config 2 ((sources Δ r A B).term k).n}
    (hy : y ∈ ((sources Δ r A B).term k).region) : Function.Injective y :=
  (sources_region ha hb Δ hr k).distinct hy

theorem sources_far (ha : A.valid) (hb : B.valid) (Δ : ℝ) (hr : r.val ≤ 1/32)
    (k : ι × κ) {y : Config 2 ((sources Δ r A B).term k).n}
    (hy : y ∈ ((sources Δ r A B).term k).region) (hx : x ∈ ringRegion) :
    ∀ i, 1 < radius (magnify 32 (x,y) i) := by
  intro i
  change 1 < radius ((32:ℝ) • (y i - x))
  rw [radius_smul (by norm_num : (0:ℝ) ≤ 32)]
  exact (ringRegion_separated hx).far hr ((sources_region ha hb Δ hr k).subset i (hy i))

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
