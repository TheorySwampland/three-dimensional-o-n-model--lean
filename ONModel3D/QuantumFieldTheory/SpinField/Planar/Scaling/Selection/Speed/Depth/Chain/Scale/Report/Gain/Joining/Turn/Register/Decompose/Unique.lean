module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Packing

/-! Recover a marked packet uniquely from its occupied parent components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}


open Translation.Vacuum (Pack touch_apart apart_touch)

theorem Components.subset (h : Components m H C) (h' : Components m H C')
    (g : Geometry m H r u δ) (he : combined C = combined C') : C ⊆ C' := by
  have hp := h.pack g
  rw [he] at hp
  have hh := hp.included (h'.pack g) (by rw [projected,projected]; exact congrArg Sigma.fst he)
  intro p h₀
  obtain ⟨q,hq,he'⟩ := mem_image.mp (hh (mem_image_of_mem Sigma.fst h₀))
  have hw := h.agrees g h₀
  rw [he] at hw
  exact (hw.eq_of_fst (h'.agrees g hq) he'.symm).symm ▸ hq

theorem Components.unique (h : Components m H C) (h' : Components m H C')
    (g : Geometry m H r u δ) (he : combined C = combined C') : C = C' :=
  Subset.antisymm (h.subset h' g he) (h'.subset h g he.symm)

theorem Components.rebuild (h : Components m H C) (g : Geometry m H r u δ)
    (he : domain C = p.1) (ha : ∀ q ∈ C, Agrees q p) : combined C = p := by
  apply Agrees.eq_of_fst (a := p) _ (.refl p) he
  refine ⟨le_of_eq he,fun X hx => ?_⟩
  obtain ⟨q,hq,hX⟩ := mem_domain.mp hx
  exact ((h.agrees g hq).2 X hX).symm.trans ((ha _ hq).2 X hX)

theorem decompose (hp : Packet H p.1) (g : Geometry m H r u δ) :
    ∃ C, Components m H C ∧ combined C = p := by
  obtain ⟨s,hs,he⟩ := Translation.Vacuum.decompose (second m H p.2) p.1
  let C := s.image (part p)
  have ha (q : Marked) (hq : q ∈ C) : Agrees q p ∧ q.1 ∈ s := by
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hq
    have h := (hs.piece hD).1
    exact ⟨part_agrees h,by rw [part_fst h]; exact hD⟩
  have hc : Components m H C := by
    refine ⟨fun q hq => (ha q hq).1.cluster hp g (hs.piece (ha q hq).2).2,?_⟩
    intro q hq a h₀ hn
    obtain ⟨hq',hs₁⟩ := ha q hq
    obtain ⟨ha',hs₂⟩ := ha a h₀
    rw [hq'.output_eq,ha'.output_eq]
    intro i hi j hj hij
    obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hi
    obtain ⟨Y,hY,hy⟩ := mem_biUnion.mp hj
    exact hs.apart hs₁ hs₂ (fun h => hn (hq'.eq_of_fst ha' h)) X hX Y hY
      (.inr (fun h => h i hx j hy hij))
  refine ⟨C,hc,hc.rebuild g ?_ (fun q hq => (ha q hq).1)⟩
  rw [← projected]
  refine Eq.trans ?_ he
  congr 1
  ext D
  constructor
  · intro hD
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hD
    exact (ha q hq).2
  intro hD
  exact mem_image.mpr ⟨part p D,mem_image_of_mem _ hD,part_fst (hs.piece hD).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
