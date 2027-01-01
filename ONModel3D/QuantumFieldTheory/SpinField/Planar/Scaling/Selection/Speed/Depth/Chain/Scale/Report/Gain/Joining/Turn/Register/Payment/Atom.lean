module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Packing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Partition.Advance

/-! Encode one marked support as one finite set of object and site pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets mem_packets grid capacity grid_capacity)
open Translation.Vacuum (edges hits distant)
open Shield.Frontier.Letter (Mesh Register Attached)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Partition (Region Objects Grouped payment value)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z ℓ : ℝ}
    {S P D V T : Objects} {M X : Region} {p q : Marked}
    {R : Register Site} {v : ℕ → ℝ}


abbrev Atom := Region × Site

def atoms (S : Objects) : Finset Atom :=
  S.biUnion fun X => X.image (fun x => (X,x))

def label (m : ℕ) (a : Atom) :=
  if a.1.card ≤ 54 then {Block.index 0 m a.2} else a.1.image (Block.index 0 m)

def tag (p : Marked) (X : Region) : Atom := (X,pick p.2 X)

def code (p : Marked) := p.1.image (tag p)

def unit (w : Region → ℝ) (a : Atom) := (a.1.card:ℝ)⁻¹ * w a.1

theorem mem_atoms {i : Atom} : i ∈ atoms S ↔ i.1 ∈ S ∧ i.2 ∈ i.1 := by
  rcases i with ⟨X,x⟩
  simp [atoms]

theorem label_tag (m : ℕ) (p : Marked) (X : Region) : label m (tag p X) = title m p.2 X :=
  rfl

theorem tag_injective (p : Marked) : Function.Injective (tag p) :=
  fun _ _ h => congrArg Prod.fst h

theorem projection (p : Marked) : (code p).image Prod.fst = p.1 := by
  simp [code,image_image,Function.comp_def,tag]

theorem code_injective : Function.Injective code := by
  intro p q h
  have hd : p.1 = q.1 := by rw [← projection p,← projection q,h]
  apply Agrees.eq_of_fst (a := q) _ (.refl q) hd
  refine ⟨le_of_eq hd,fun X hx => ?_⟩
  have ht : tag p X ∈ code q := h ▸ (mem_image_of_mem (tag p) hx : tag p X ∈ code p)
  obtain ⟨Y,_,he⟩ := mem_image.mp ht
  have hy : Y = X := congrArg Prod.fst he
  subst Y
  exact (congrArg Prod.snd he).symm

theorem code_subset (h : p.1 ⊆ S) : code p ⊆ atoms S := by
  intro i hi
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
  exact mem_atoms.mpr ⟨h hX,pick_mem p.2 hX⟩

theorem code_price (p : Marked) (w : Region → ℝ) :
    (∏ i ∈ code p, unit w i) = price p.1 * ∏ X ∈ p.1, w X := by
  rw [code,prod_image (tag_injective p).injOn,price_product,← prod_mul_distrib]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
