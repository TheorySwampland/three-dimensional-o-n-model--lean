module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Chain

/-! Replace one separated component at a time. The exterior can
contain both old and new components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open scoped Classical

variable {I J X Y A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {G : Gas I} {H : Gas X} {S : Finset I} {T : Finset (Finset X)}
    {φ : A →ₗ[ℂ] ℂ} {ψ : B →ₗ[ℂ] ℂ}

def Exchange (G : Gas I) (S : Finset I) (V W : I → A) (φ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ i ∈ S, ∀ u v : Finset I, insert i (u ∪ v) ∈ G.families S →
    i ∉ u ∪ v → Disjoint u v →
    φ (V i * ((∏ j ∈ u, V j) * ∏ j ∈ v, W j)) =
      φ (W i * ((∏ j ∈ u, V j) * ∏ j ∈ v, W j))

variable {V W : I → A}

theorem Exchange.product (h : Exchange G S V W φ) (u v : Finset I)
    (hv : u ∪ v ∈ G.families S) (hd : Disjoint u v) :
    φ ((∏ j ∈ u, V j) * ∏ j ∈ v, W j) = φ (∏ j ∈ u ∪ v, W j) := by
  induction u using Finset.induction_on generalizing v with
  | empty => simp
  | @insert i u hi ih =>
    obtain ⟨hi',hd⟩ := disjoint_insert_left.mp hd
    rw [insert_union] at hv
    have he := h i ((G.mem_families.mp hv).1 (mem_insert_self ..)) u v hv
      (notMem_union.mpr ⟨hi,hi'⟩) hd
    rw [prod_insert hi,mul_assoc,he,mul_left_comm,← prod_insert hi',insert_union,← union_insert]
    exact ih _ (by rwa [union_insert]) (disjoint_insert_right.mpr ⟨hi,hd⟩)

theorem Exchange.family (h : Exchange G S V W φ) (t : Finset I) (ht : t ∈ G.families S) :
    φ (∏ i ∈ t, V i) = φ (∏ i ∈ t, W i) := by
  simpa only [prod_empty,mul_one,union_empty] using
    h.product t ∅ (by simpa only [union_empty] using ht) (disjoint_empty_right _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
