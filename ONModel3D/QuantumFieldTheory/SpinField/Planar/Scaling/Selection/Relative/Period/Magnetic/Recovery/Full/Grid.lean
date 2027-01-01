module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Frames
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty

/-! The empty exterior reading is unchanged by a common change of placement frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Slot (Mass point)
open Placement (Layout)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Initial.Place (Invariant act compose)
open Recovery.Local (letter multiply)
open Seed (frameAt OnGrid resize)
open MvPowerSeries
open scoped Classical

variable {κ ι A : Type} {F : Network.Flow.Frame κ} {q u d : ℝ} {k n : ℕ} {η : Wide}
    {P : Probes n F u} {R : Family → Jet ℂ n}
    (p : Chart η P R) (hr : Invariant F R) (hA : 1 ≤ F.protect) (hq : q < 1/2)

include p hr

theorem reframed (L T : Layout F q u k) (τ : Sphere)
    (he : ∀ i, compose τ (frameAt L i) = frameAt T i)
    (Y : Fin k → Values n (Mass F q)) :
    pair (P Placement.empty) (multiply n (L.product η hA hq) Y) =
      pair (P Placement.empty) (multiply n (T.product η hA hq) Y) := by
  rw [test_product,test_product]
  refine sum_congr rfl fun σ _ => congrArg (· * Local.factor σ) ?_
  refine Seed.normal_scalar p (Seed.product_normal L η hA hq)
    (Seed.product_normal T η hA hq) (O := Placement.empty) (fun w => ?_) (fun i => Y i (σ i))
  simp only [Function.comp_def]
  rw [L.product_point,T.product_point,p.point_eq,p.point_eq,empty_join,empty_join]
  refine hr τ _ _ ⟨(L.assemble w).property.1,(L.assemble w).property.2.1⟩
    ⟨(T.assemble w).property.1,(T.assemble w).property.2.1⟩ ?_
  ext z
  rw [mem_image,Seed.slot_nodes T]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,a,ha,rfl⟩ := (Seed.slot_nodes L w v).mp hv
    exact ⟨i,a,ha,by rw [Seed.act_compose,he]⟩
  rintro ⟨i,a,ha,rfl⟩
  exact ⟨_,(Seed.slot_nodes L w _).mpr ⟨i,a,ha,rfl⟩,by rw [Seed.act_compose,he]⟩

theorem grid_read (hp : 0 < u) (D : Finset Site) (hd : 0 < d)
    (L : Layout F q u D.card) (T : Layout F q u D.card)
    (hl : OnGrid D L d) (ht : OnGrid D T (Cylinder.unit F D hp).val)
    (Y : Fin D.card → Values n (Mass F q)) :
    pair (P Placement.empty) (multiply n (L.product η hA hq) Y) =
      pair (P Placement.empty) (multiply n (T.product η hA hq) Y) := by
  refine reframed p hr hA hq L T (resize ⟨d,hd⟩ (Cylinder.unit F D hp)) (fun i => ?_) Y
  have hs : L.scale i = ⟨d,hd⟩ := Subtype.ext (hl.scale i)
  have ht' : T.scale i = Cylinder.unit F D hp := Subtype.ext (ht.scale i)
  rw [frameAt,frameAt,hl.center,ht.center,hs,ht']
  exact Seed.resize_frame _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
