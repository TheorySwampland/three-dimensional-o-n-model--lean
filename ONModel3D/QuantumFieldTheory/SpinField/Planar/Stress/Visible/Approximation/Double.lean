module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Factor

/-! # Endpoint marginals after one cut or two concentric cuts -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Filter NonGaussian WallGate
open scoped Topology

open LayerBridge.Twist
open XY.Current (internalBonds mem_internal)
open Construction.WallGate
variable {Ω : Finset Site}

theorem marginal_cut (o : ↥Ω) {r : ℕ} {S T : Finset Site}
    (hr : box r ⊆ Ω) (hS : S ⊆ box r) (hT : T ⊆ Ω \ box r) (x : ↥Ω → Circle) :
    marginal (region Ω (S ∪ T))
      (Tube.weight betaChi o (Cut.edges (internalBonds Ω) r)) x =
    marginal (region Ω S) (induced betaChi o (box r)) x *
      marginal (region Ω T) (induced betaChi o (Ω \ box r)) x := by
  have hd : Disjoint (box r) (Ω \ box r) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  rw [Cut.weight_edges o hr, region_union]
  exact marginal_mul (I := ↥Ω) (continuous_graphWeight _ _ _) (continuous_graphWeight _ _ _)
    (graphWeight_pos _ _ _) (graphWeight_pos _ _ _) (region_disjoint hd)
    (region_mono hS) (region_mono hT) (fun _ _ h => induced_depends betaChi o hr _ _ h)
    (fun _ _ h => induced_depends betaChi o Finset.sdiff_subset _ _ h) x

private theorem double_factor (o : ↥Ω) {r s : ℕ} (hs : box s ⊆ Ω) (hrs : box r ⊆ box s) :
    Tube.weight betaChi o (Cut.edges (Cut.edges (internalBonds Ω) s) r) =
      fun z => (induced betaChi o (box r) z * induced betaChi o (Ω \ box s) z) *
        induced betaChi o (box s \ box r) z := by
  let D := Cut.edges (Cut.edges (internalBonds Ω) s) r
  have h₁ : internalBonds (box r) ⊆ D := by
    intro e he
    obtain ⟨hx, hy⟩ := mem_internal.mp he
    exact Cut.mem_edges.mpr ⟨Cut.mem_edges.mpr ⟨mem_internal.mpr
      ⟨hs (hrs hx), hs (hrs hy)⟩, iff_of_true (hrs hx) (hrs hy)⟩, iff_of_true hx hy⟩
  have h₂ : internalBonds (Ω \ box s) ⊆ D \ internalBonds (box r) := by
    intro e he
    obtain ⟨hx, hy⟩ := mem_internal.mp he
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy, hy'⟩ := Finset.mem_sdiff.mp hy
    have hx₀ := mt (@hrs e.1) hx'
    have hy₀ := mt (@hrs (target e)) hy'
    exact Finset.mem_sdiff.mpr ⟨Cut.mem_edges.mpr ⟨Cut.mem_edges.mpr
      ⟨mem_internal.mpr ⟨hx, hy⟩, iff_of_false hx' hy'⟩, iff_of_false hx₀ hy₀⟩,
      fun h => hx₀ (mem_internal.mp h).1⟩
  have he : (D \ internalBonds (box r)) \ internalBonds (Ω \ box s) =
      internalBonds (box s \ box r) := by
    ext e
    simp only [Finset.mem_sdiff, D, Cut.mem_edges, mem_internal]
    constructor
    · rintro ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩
      have hxs : e.1 ∈ box s := by
        by_contra hx₀
        exact h₆ ⟨⟨h₁, hx₀⟩, ⟨h₂, mt h₃.mpr hx₀⟩⟩
      have hxr : e.1 ∉ box r := fun h => h₅ ⟨h, h₄.mp h⟩
      exact ⟨⟨hxs, hxr⟩, ⟨h₃.mp hxs, mt h₄.mpr hxr⟩⟩
    · rintro ⟨⟨hxs, hxr⟩, ⟨hys, hyr⟩⟩
      exact ⟨⟨⟨⟨⟨hs hxs, hs hys⟩, iff_of_true hxs hys⟩, iff_of_false hxr hyr⟩,
        fun h => hxr h.1⟩, fun h => h.1.2 hxs⟩
  funext z
  change Tube.weight betaChi o D z = _
  rw [← Door.weight_sdiff o h₁ z, ← Door.weight_sdiff o h₂ z, he]
  simp only [Tube.weight_internal, mul_assoc]

private theorem marginal_independent (o : ↥Ω) {A B U S T : Finset Site}
    (ha : A ⊆ Ω) (hb : B ⊆ Ω) (hu : U ⊆ Ω) (hd : Disjoint A B)
    (he : Disjoint (A ∪ B) U) (hS : S ⊆ A) (hT : T ⊆ B) (x : ↥Ω → Circle) :
    marginal (region Ω (S ∪ T))
      (fun z => (induced betaChi o A z * induced betaChi o B z) * induced betaChi o U z) x =
      marginal (region Ω S) (induced betaChi o A) x *
        marginal (region Ω T) (induced betaChi o B) x := by
  have hAB : DependsOn (fun z => induced betaChi o A z * induced betaChi o B z)
      (region Ω (A ∪ B) : Set ↥Ω) := by
    intro z w h
    exact congrArg₂ (· * ·)
      (induced_depends _ o ha z w fun i hi => h i (region_mono Finset.subset_union_left hi))
      (induced_depends _ o hb z w fun i hi => h i (region_mono Finset.subset_union_right hi))
  have hc : Continuous (fun z => induced betaChi o A z * induced betaChi o B z) :=
    (continuous_graphWeight _ _ _).fun_mul (continuous_graphWeight _ _ _)
  have hp (z) : 0 < induced betaChi o A z * induced betaChi o B z :=
    mul_pos (graphWeight_pos _ _ _ _) (graphWeight_pos _ _ _ _)
  refine (marginal_single (V := induced betaChi o U) hc (continuous_graphWeight _ _ _) hp (graphWeight_pos _ _ _)
    (region_disjoint he) (region_mono (Finset.union_subset_union hS hT))
    hAB (fun _ _ h => induced_depends betaChi o hu _ _ h) x).trans ?_
  rw [region_union]
  exact marginal_mul (I := ↥Ω) (continuous_graphWeight _ _ _) (continuous_graphWeight _ _ _)
    (graphWeight_pos _ _ _) (graphWeight_pos _ _ _) (region_disjoint hd)
    (region_mono hS) (region_mono hT) (fun _ _ h => induced_depends betaChi o ha _ _ h)
    (fun _ _ h => induced_depends betaChi o hb _ _ h) x

theorem marginal_double (o : ↥Ω) {r s : ℕ} {S T : Finset Site}
    (_hr : 1 ≤ r) (hs : box s ⊆ Ω) (hrs : r + 2 ≤ s)
    (hS : S ⊆ box r) (hT : T ⊆ Ω \ box s) (x : ↥Ω → Circle) :
    marginal (region Ω (S ∪ T))
      (Tube.weight betaChi o (Cut.edges (Cut.edges (internalBonds Ω) s) r)) x =
      marginal (region Ω S) (induced betaChi o (box r)) x *
        marginal (region Ω T) (induced betaChi o (Ω \ box s)) x := by
  have hr := Critical.Cut.box_subset (show r ≤ s by omega)
  rw [double_factor o hs hr]
  refine marginal_independent o (hr.trans hs) Finset.sdiff_subset
    (Finset.sdiff_subset.trans hs) ?_ ?_ hS hT x
  · exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (hr hx)
  · refine Finset.disjoint_left.mpr fun _ hx hy => ?_
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp hy).2 h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hy).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
