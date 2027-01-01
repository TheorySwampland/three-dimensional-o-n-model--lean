module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Branch

/-! The active descendants of distinct lattice cells are disjoint at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular)
open Selection.Return.Local
open scoped Classical Topology

open Full (Child)
open Letter (Pattern)

variable {A : Type} [Fintype A] {m d : ℕ} {l : ℝ} {D X : Finset Site}


abbrev Leaf (m : ℕ) (l : ℝ) (d : ℕ) := Fin d → Child m l

def arrive : ∀ {d : ℕ}, Site → Leaf m l d → Site
  | 0,i,_ => i
  | d+1,i,p => arrive (d := d) (branch m l i (p 0)) (Fin.tail p)

theorem arrive_cons (i : Site) (j : Child m l) (p : Leaf m l d) :
    arrive i (Fin.cons j p : Leaf m l (d+1)) = arrive (branch m l i j) p := by
  rw [arrive,Fin.cons_zero,Fin.tail_cons]

theorem arrive_pair {i i' : Site} {p p' : Leaf m l d}
    (h : arrive i p = arrive i' p') : i = i' ∧ p = p' := by
  induction d generalizing i i' with
  | zero => exact ⟨h,Subsingleton.elim _ _⟩
  | succ d ih =>
    rw [arrive,arrive] at h
    obtain ⟨hb,ht⟩ := ih h
    obtain ⟨hi,hh⟩ := branch_pair hb
    refine ⟨hi,funext fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact hh
    | succ j => exact congrFun ht j

def forest (m : ℕ) (l : ℝ) (d : ℕ) (D : Finset Site) :=
  Finset.univ.image fun z : ↥D × Leaf m l d => arrive z.1.val z.2

theorem mem_forest (i : ↥D) (p : Leaf m l d) :
    arrive i.val p ∈ forest m l d D :=
  Finset.mem_image.mpr ⟨(i,p),Finset.mem_univ _,rfl⟩

def leaves (m : ℕ) (l : ℝ) (d : ℕ) (D : Finset Site) :
    (↥D × Leaf m l d) ≃ ↥(forest m l d D) :=
  Equiv.ofBijective (fun z => ⟨_,mem_forest z.1 z.2⟩) (by
    constructor
    · rintro ⟨i,p⟩ ⟨i',p'⟩ h
      obtain ⟨hi,hp⟩ := arrive_pair (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext hi) hp
    rintro ⟨i,hi⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨z,rfl⟩)

theorem leaves_val (i : ↥D) (p : Leaf m l d) :
    (leaves m l d D (i,p)).val = arrive i.val p := rfl

def children (m : ℕ) (l : ℝ) (D : Finset Site) := forest m l 1 D

def sprout (m : ℕ) (l : ℝ) (D : Finset Site) :
    (↥D × Child m l) ≃ ↥(children m l D) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) (Child m l)).symm).trans
    (leaves m l 1 D)

theorem next_val (i : ↥D) (j : Child m l) : (sprout m l D (i,j)).val = branch m l i.val j := rfl

theorem covers_next (m : ℕ) (l : ℝ) (D : Finset Site) : Covers m l D (children m l D) :=
  fun i j => (sprout m l D (i,j)).property

theorem down (h : forest m l (d+1) D ⊆ X) :
    forest m l d (children m l D) ⊆ X := by
  intro i hi
  obtain ⟨⟨z,p⟩,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨⟨w,j⟩,rfl⟩ := (sprout m l D).surjective z
  apply h
  exact (arrive_cons w.val j p) ▸ mem_forest w (Fin.cons j p : Leaf m l (d+1))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
