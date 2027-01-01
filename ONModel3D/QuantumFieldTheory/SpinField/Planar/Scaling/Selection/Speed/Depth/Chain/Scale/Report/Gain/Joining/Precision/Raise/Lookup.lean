module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Raw

/-! Decode a site from the actual joint packet record. No ordering is imposed on the unused coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Recovery.Letter (Word)
open Register (support)
variable {A : Type} {B : Finset Site} (h : Packet H D) (a₀ : A) (x : Record A h B)

theorem unique_site {i j : Fin D.card} {z : Site}
    (hi : z ∈ Cluster.site h i) (hj : z ∈ Cluster.site h j) : i = j := by
  have he : Cluster.site h i = Cluster.site h j := by
    by_contra hn
    have hz := h.apart _ (h.enumerate i).property _ (h.enumerate j).property hn _ hi _ hj
    rw [sub_self,norm_zero] at hz
    exact hz.not_ge (h.nonneg (h.enumerate i).property)
  exact h.enumerate.injective (Subtype.ext he)

def lookup (z : Site) : A :=
  if hb : z ∈ B then x.2 (B.equivFin ⟨z,hb⟩)
  else if he : ∃ i, z ∈ Cluster.site h i then x.1 he.choose ⟨z,he.choose_spec⟩
  else a₀

theorem lookup_idle {z : Site} (hz : z ∈ B) :
    lookup h a₀ x z = x.2 (B.equivFin ⟨z,hz⟩) := by rw [lookup,dite_eq_left hz]

theorem lookup_occupied (hd : Disjoint (support D) B)
    {z : Site} (i : Fin D.card) (hi : z ∈ Cluster.site h i) :
    lookup h a₀ x z = x.1 i ⟨z,hi⟩ := by
  have hn : z ∉ B := disjoint_left.mp hd
    (mem_biUnion.mpr ⟨_,(h.enumerate i).property,hi⟩)
  have he : ∃ j, z ∈ Cluster.site h j := ⟨i,hi⟩
  rw [lookup,dite_eq_right hn,dite_eq_left he]
  have hij := unique_site h he.choose_spec hi
  subst i
  rfl

theorem lookup_other {z : Site} (hz : z ∉ support D) (hb : z ∉ B) :
    lookup h a₀ x z = a₀ := by
  rw [lookup,dite_eq_right hb]
  exact dite_eq_right fun ⟨i,hi⟩ => hz (mem_biUnion.mpr ⟨_,(h.enumerate i).property,hi⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
