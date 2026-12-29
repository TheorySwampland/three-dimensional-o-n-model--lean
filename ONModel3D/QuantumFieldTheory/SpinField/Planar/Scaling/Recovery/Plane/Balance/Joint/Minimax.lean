module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Sion

/-! A strict pointwise upper bound becomes uniform in the compact variable by Sion's theorem. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Set

theorem uniform_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set E} {Y : Set F}
    {f : E → F → ℝ} {a : ℝ} (hne : X.Nonempty) (hk : IsCompact X)
    (hx : Convex ℝ X) (hy : Convex ℝ Y)
    (hc : ∀ y ∈ Y, ContinuousOn (fun x => f x y) X)
    (hd : ∀ y ∈ Y, ConcaveOn ℝ X (fun x => f x y))
    (he : ∀ x ∈ X, ContinuousOn (f x) Y) (hf : ∀ x ∈ X, ConvexOn ℝ Y (f x))
    (hlt : ∀ x ∈ X, ∃ y ∈ Y, f x y < a) :
    ∃ y ∈ Y, ∀ x ∈ X, f x y < a := by
  let U (y : Y) : Set X := {x | f x y < a}
  have hU (y : Y) : IsOpen (U y) :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (hc y y.property)) continuous_const
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hk
  have hcover : (Set.univ : Set X) ⊆ ⋃ y, U y := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := hlt x x.property
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let s : Set F := Subtype.val '' (t : Set Y)
  have hfinite : s.Finite := t.finite_toSet.image _
  have hsub : s ⊆ Y := Subtype.coe_image_subset Y _
  have hneg (x : E) (hx' : x ∈ X) : ∃ y ∈ s, -a < -f x y := by
    obtain ⟨y,hyt,hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (⟨x,hx'⟩ : X)))
    exact ⟨y,⟨y,hyt,rfl⟩,neg_lt_neg hxy⟩
  obtain ⟨y,hy',hxy⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
    (f := fun x y => -f x y) hne hk
    (fun y hy' => (hc y hy').neg.lowerSemicontinuousOn)
    (fun y hy' => (hd y hy').neg.quasiconvexOn) hy
    (fun x hx' => (he x hx').neg.upperSemicontinuousOn)
    (fun x hx' => (hf x hx').neg.quasiconcaveOn) hx hfinite hsub hneg
  exact ⟨y,hy',fun x hx' => neg_lt_neg_iff.mp (hxy x hx')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
