module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor

/-! The active channel addresses are a disjoint subfamily of the fine
blocks. A marked offset in the full central cube either gives one
active coordinate of the central site or contributes zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report
open Meet
open Finset

variable {m : ℕ} {K : Channel (width m) A}
    {W : Reader A} {Δ : ℝ} {S : Finset Site} {V : Field 2 → A → ℝ} {H : Field 2 → ℝ}

open Recovery.Layer.Band.Tree (child_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)

def address (hc : Mixing.Interior K) (S : Finset Site) :
    ↥S × ↥K.cell ≃ ↥(K.support S) := by
  refine Equiv.ofBijective (fun p => K.address p.1 p.2) ⟨?_,?_⟩
  · rintro ⟨i,j⟩ ⟨u,v⟩ h
    have he : Recovery.Layer.Band.Tree.child m i.val (Terminal.cell hc j) =
        Recovery.Layer.Band.Tree.child m u.val (Terminal.cell hc v) :=
      congrArg Subtype.val h
    have hi := mem_tile.mp (child_mem m i.val (Terminal.cell hc j))
    rw [he,mem_tile.mp (child_mem m u.val (Terminal.cell hc v))] at hi
    obtain rfl : i = u := Subtype.ext hi.symm
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  · rintro ⟨x,hx⟩
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact ⟨(⟨i,hi⟩,⟨d,hd⟩),rfl⟩

def unpack (hc : Mixing.Interior K) (S : Finset Site) :
    (↥(K.support S) → A) ≃ (↥S → ↥K.cell → A) where
  toFun x i j := x (K.address i j)
  invFun y d := y ((address hc S).symm d).1 ((address hc S).symm d).2
  left_inv := by
    intro x
    funext d
    exact congrArg x ((address hc S).apply_symm_apply d)
  right_inv := by
    intro y
    funext i j
    change y ((address hc S).symm (address hc S (i,j))).1
      ((address hc S).symm (address hc S (i,j))).2 = _
    rw [Equiv.symm_apply_apply]

def cells (K : Channel (width m) A) (W : Reader A) (Δ : ℝ) (S : Finset Site)
    (ω : Field 2) (i : ↥S) (j : ↥K.cell) :=
  W.sensor.read (Sensor.D Δ m ω) (K.address i j).val

theorem grouped (hc : Mixing.Interior K) (W : Reader A) (Δ : ℝ) (S : Finset Site)
    (ω : Field 2) (x : ↥S → A) (y : ↥(K.support S) → A) :
    probability W (K.support S) y (Sensor.D Δ m ω) * (K.block S y).mass x =
      readout (cells K W Δ S ω) K.rule x (unpack hc S y) := by
  have he := Fintype.prod_equiv (address hc S)
    (fun z => ((cells K W Δ S ω z.1 z.2).mass (y (address hc S z))))
    (fun j => (W.sensor.read (Sensor.D Δ m ω) j.val).mass (y j)) (fun _ => rfl)
  rw [Fintype.prod_prod_type] at he
  exact congrArg (· * (K.block S y).mass x) he.symm

theorem conditionals (K : Channel (width m) A) (W : Reader A)
    (Δ : ℝ) (S : Finset Site) (x : ↥S → A) (ω : Field 2) (i : ↥S) :
    ((Law.array (cells K W Δ S ω i)).bind K.rule).mass (x i) =
      ((Sensor.step Δ K W).sensor.read ω i.val).mass (x i) := by
  rw [Sensor.step_read]
  rfl

theorem offset (hc : Mixing.Interior K) (hs : 0 ∈ S) (u : ↥(box m)) :
    u.val ∈ K.support S ↔ u.val ∈ K.cell := by
  constructor
  · intro hu
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp hu
    obtain ⟨j,hj,he⟩ := mem_image.mp hw
    have hv : Recovery.Layer.Band.Tree.child m i (Terminal.cell hc ⟨j,hj⟩) = u.val := he
    have hz := mem_tile.mp (child_mem m i (Terminal.cell hc ⟨j,hj⟩))
    rw [hv,show u.val = Recovery.Layer.Band.Tree.child m 0 u by
      simp [Recovery.Layer.Band.Tree.child],mem_tile.mp (child_mem m 0 u)] at hz
    subst i
    rw [smul_zero,zero_add] at he
    exact he ▸ hj
  intro hu
  exact mem_biUnion.mpr ⟨0,hs,mem_image.mpr ⟨u.val,hu,by rw [smul_zero,zero_add]⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
