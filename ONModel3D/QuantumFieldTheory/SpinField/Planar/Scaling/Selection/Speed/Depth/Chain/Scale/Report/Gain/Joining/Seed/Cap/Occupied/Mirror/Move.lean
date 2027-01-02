module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Vacuum

/-! Rescale all occupied sites at once and retain the complete high-sheet multilinear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Network Network.Flow Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial.Place (Invariant act compose)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose product_normal separate_eq)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Precision.Visit (chartLayout dilation_width dilation)
open Recovery.Layer.Match
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables}
    {n m ℓ N H : ℕ} {V : Finset Site} {b d u : ℝ}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {L : Layout F u b n} {T : Layout F u d n}

theorem transfer_nodes (τ : Sphere) (he : ∀ i, compose τ (frameAt L i) = frameAt T i)
    (x : Fin n → Local F u) :
    (nodes (L.assemble x).val).image (act τ) = nodes (T.assemble x).val := by
  ext z
  rw [mem_image,slot_nodes T]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,w,hw,rfl⟩ := (slot_nodes L _ _).mp hv
    exact ⟨i,w,hw,by rw [act_compose,he]⟩
  rintro ⟨i,w,hw,rfl⟩
  exact ⟨_,(slot_nodes L x _).mpr ⟨i,w,hw,rfl⟩,by rw [act_compose,he]⟩

theorem move_layout (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hb : b < 1/2) (hd : d < 1/2) (τ : Sphere)
    (he : ∀ i, compose τ (frameAt L i) = frameAt T i) (x : Fin n → Mass F u) :
    Cylinder.read hA hb θ o (F.slice o θ.width) (L.product θ hA hu x) =
      Cylinder.read hA hd θ o (F.slice o θ.width) (T.product θ hA hu x) := by
  refine separate_eq θ (product_normal L θ hA hu _) (product_normal T θ hA hu _) ?_ x
  intro w
  simp only [Function.comp_def,L.product_point,T.product_point]
  change Cylinder.read hA hb θ o (F.slice o θ.width) (Slot.point θ (L.assemble w)) =
    Cylinder.read hA hd θ o (F.slice o θ.width) (Slot.point θ (T.assemble w))
  rw [Cylinder.read_point,Cylinder.read_point,F.put_slice]
  exact hi τ _ _ ⟨(L.assemble w).property.1,(L.assemble w).property.2.1⟩
    ⟨(T.assemble w).property.1,(T.assemble w).property.2.1⟩ (transfer_nodes τ he w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
