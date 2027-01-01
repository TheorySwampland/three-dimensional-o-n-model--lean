module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Tiling

/-! Descendants of one cell are translates of the descendants of the origin, one separate translate per child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {t : ℕ} {O : Family}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Full (Child probability)
variable {J : Type} [Fintype J] {m d : ℕ} {l : ℝ}
    {X D : Finset Site} {K : Reference.Channel (width m) J}

def offset (m d : ℕ) (i : Site) := width m ^ d • i

def crown (m : ℕ) (l : ℝ) (d : ℕ) := forest m l d {0}

theorem arrive_translate (i j : Site) (p : Leaf m l d) :
    arrive (i+j) p = offset m d i + arrive j p := by
  induction d generalizing i j with
  | zero => simp [arrive,offset]
  | succ d ih =>
    have hb : branch m l (i+j) (p 0) = width m • i + branch m l j (p 0) := by
      rw [branch,smul_add,add_assoc,branch]
    rw [arrive,hb,ih,arrive,offset,offset,pow_succ,mul_smul]

theorem arrive_at (i : Site) (p : Leaf m l d) :
    arrive i p = offset m d i + arrive 0 p := by
  simpa only [add_zero] using arrive_translate i 0 p

def shiftChild (m : ℕ) (l : ℝ) (d : ℕ) (i : Child m l) :=
  offset m d (Full.position m l i)

theorem arrive_step (i : Child m l) (p : Leaf m l d) :
    arrive 0 (Fin.cons i p : Leaf m l (d+1)) = shiftChild m l d i + arrive 0 p := by
  rw [arrive_cons,branch,smul_zero,zero_add,shiftChild]
  exact arrive_at _ _

theorem crown_iff (z : Site) : z ∈ crown m l d ↔ ∃ p : Leaf m l d, arrive 0 p = z := by
  constructor
  · intro hz
    obtain ⟨⟨⟨i,hi⟩,p⟩,_,rfl⟩ := mem_image.mp hz
    obtain rfl := mem_singleton.mp hi
    exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact mem_forest (D := {0}) ⟨0,mem_singleton_self 0⟩ p

def tipSite (p : Leaf m l d) : ↥(crown m l d) := ⟨_,(crown_iff _).mpr ⟨p,rfl⟩⟩

theorem parent_shift (m : ℕ) (l : ℝ) (d : ℕ) :
    UnionOf (shiftChild m l d) (fun _ => crown m l d) (crown m l (d+1)) := by
  intro z
  rw [crown_iff]
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨p 0,_,(tipSite (d := d) (Fin.tail p)).property,?_⟩
    change _ + arrive 0 (Fin.tail p : Leaf m l d) = _
    rw [← arrive_step,Fin.cons_self_tail]
  rintro ⟨i,w,hw,rfl⟩
  obtain ⟨p,rfl⟩ := (crown_iff _).mp hw
  exact ⟨Fin.cons i p,arrive_step i p⟩

theorem crown_zero (m : ℕ) (l : ℝ) : crown m l 0 = {0} := by
  ext z
  rw [crown_iff,mem_singleton]
  exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨Fin.elim0,h.symm⟩⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
