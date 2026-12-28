module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Gram

/-! Transporting separated supports through similarities and inversion.
Disjointness is required only within a word, never across the terms of
a signed sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (inv_injective)

variable {S R : Set (Point 2)} {A : Table ι} {B : Table κ}

structure Block.InRegion (a : Block) (S : Set (Point 2)) : Prop where
  compact : a.compact
  subset : ∀ i, tsupport ⇑(a.f i) ⊆ S
  separate : Pairwise fun i j => Disjoint (tsupport ⇑(a.f i)) (tsupport ⇑(a.f j))

namespace Block.InRegion

variable {a b : Block}

theorem map (ha : a.InRegion S) {T : RealTest → RealTest} {u : Point 2 → Point 2}
    (hc : (a.map T).compact) (hu : Function.Injective u)
    (ht : ∀ i, tsupport ⇑(T (a.f i)) ⊆ u '' tsupport ⇑(a.f i)) :
    (a.map T).InRegion (u '' S) := by
  refine ⟨hc, fun i => (ht i).trans (Set.image_mono (ha.subset i)), ?_⟩
  intro i j hij
  exact Disjoint.mono (ht i) (ht j) (Set.disjoint_image_of_injective hu (ha.separate hij))

theorem join (ha : a.InRegion S) (hb : b.InRegion R) (hd : Disjoint S R) :
    (a.join b).InRegion (S ∪ R) := by
  refine ⟨Block.compact_join ha.compact hb.compact, ?_, ?_⟩
  · intro i
    change Fin (a.n+b.n) at i
    cases i using Fin.addCases with
    | left i =>
      simpa only [Block.join, Fin.append_left] using (ha.subset i).trans (Set.subset_union_left (t := R))
    | right i =>
      simpa only [Block.join, Fin.append_right] using (hb.subset i).trans (Set.subset_union_right (s := S))
  · intro i j hij
    change Fin (a.n+b.n) at i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Block.join, Fin.append_left, Fin.append_right]
    · exact ha.separate (fun h => hij (congrArg _ h))
    · exact Disjoint.mono (ha.subset _) (hb.subset _) hd
    · exact Disjoint.mono (hb.subset _) (ha.subset _) hd.symm
    · exact hb.separate (fun h => hij (congrArg _ h))

end Block.InRegion

namespace Table

def InRegion (A : Table ι) (S : Set (Point 2)) : Prop := ∀ i, (A.term i).InRegion S

theorem valid.region (ha : A.valid) :
    A.InRegion {y | y ≠ 0 ∧ radius y < 1} := fun i =>
  ⟨(ha i).compact, fun j y h => (ha i).inside j y h, (ha i).disjoint⟩

namespace InRegion

theorem mono (ha : A.InRegion S) (h : S ⊆ R) : A.InRegion R :=
  fun i => ⟨(ha i).compact, fun j => ((ha i).subset j).trans h, (ha i).separate⟩

theorem compact (ha : A.InRegion S) : A.compact := fun i => (ha i).compact

theorem good (ha : A.InRegion S) (h : 0 ∉ S) : A.good :=
  fun i => Block.good_of (ha i).compact (fun j hj => h ((ha i).subset j hj))

theorem valid (ha : A.InRegion S) (h : ∀ y ∈ S, y ≠ 0 ∧ radius y < 1) : A.valid :=
  fun i => ⟨(ha i).compact, fun j y hy => h y ((ha i).subset j hy), (ha i).separate⟩

theorem mul (ha : A.InRegion S) (u : ℝ) : (A.mul u).InRegion S := ha

theorem join (ha : A.InRegion S) (hb : B.InRegion R) (hd : Disjoint S R) :
    (A.join B).InRegion (S ∪ R) := fun _ => (ha _).join (hb _) hd

theorem place (ha : A.InRegion S) (Δ : ℝ) (r : Spacing) (x : Point 2) :
    (A.place Δ r x).InRegion ((fun y => r.val • y + x) '' S) := by
  have hu : Function.Injective (fun y : Point 2 => r.val • y + x) :=
    fun _ _ he => (Dilation.space r).injective (add_right_cancel he)
  exact fun i => (ha i).map ((ha i).compact.place Δ r x) hu
    (fun j => placeTest_support Δ r x ((ha i).compact j))

theorem invert (ha : A.InRegion S) (h : 0 ∉ S) (Δ : ℝ) :
    (A.invert Δ).InRegion (inversion '' S) :=
  fun i => (ha i).map (((ha.good h) i).invert Δ).compact inv_injective
    (fun j => (kelvin_acts Δ).support (ha.good h i j))

end InRegion

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
