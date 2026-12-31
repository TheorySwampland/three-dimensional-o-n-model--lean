module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Compress

/-! After compression the complete terminal word remains
available to the outer score. The retained fine data include all
sites on the respective sides of the chosen annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Recovery.Layer.Band.Tree (combine extract extra root group index_iff offset)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Critical Finset
open WordJet (Direction)
open scoped Classical
variable {A H T : Type} {r p n L N : ℕ}

def raw (x : Full A H r L N) : Word H (combine N r) := (group H N r).symm x.2

def Inner (p : ℕ) (f : Full A H r L N → T) :=
  ∀ x y, (∀ i : ↥(box (combine N r)), i.val ∈ box (combine p r) → raw x i = raw y i) → f x = f y

def Outer (n : ℕ) (f : Full A H r L N → T) :=
  ∀ x y, x.1 = y.1 → (∀ i : ↥(box (combine N r)), i.val ∉ box (combine n r) → raw x i = raw y i) → f x = f y

def Divides (p n : ℕ) (F : Full A H r L N → Direction) :=
  ∃ u v : Full A H r L N → Direction, (∀ x, F x = u x * v x) ∧ Inner p u ∧ Outer n v

variable (hp : p ≤ n) (hn : n ≤ L) (hL : L ≤ N)

theorem Inner.reads {f : Full A H r L N → T} (hf : Inner p f) :
    Reads (near ∘ trim hp hn hL) f := by
  intro x y he
  refine hf x y fun i hi => ?_
  exact congrFun he ⟨i.val,hi⟩

theorem Outer.reads {f : Full A H r L N → T} (hf : Outer n f) :
    Reads (far ∘ trim hp hn hL) f := by
  intro x y he
  have hw : Ring.divide A hn x.1 = Ring.divide A hn y.1 :=
    congrArg (fun z => (z.1,z.2.2)) he
  have hg : extra n x.2 = extra n y.2 := congrArg (fun z => z.2.1.2) he
  refine hf x y ((Ring.divide A hn).injective hw) fun i hi => ?_
  let u := index 0 r i.val
  have hu : u ∈ box N \ box n :=
    mem_sdiff.mpr ⟨index_iff.mpr i.property,fun h => hi (index_iff.mp h)⟩
  exact congrFun (congrFun hg ⟨u,hu⟩) (offset r i.val)

theorem Divides.factors {F : Full A H r L N → Direction} (h : Divides p n F) :
    Factors (near ∘ trim hp hn hL) (far ∘ trim hp hn hL) F := by
  obtain ⟨u,v,he,hu,hv⟩ := h
  exact ⟨u,v,he,hu.reads hp hn hL,hv.reads hp hn hL⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
