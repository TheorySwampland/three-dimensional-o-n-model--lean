module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Orientation

/-!
# Separating one moving arm from the remaining five

The residual group contains the marked insertion at the origin.
The chosen arm moves as a unit, along a direction orthogonal to the cut.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {a q : Arm} {n d : ℕ} {B : Arm → Block} {u : ℤ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

def rest (a : Arm) (B : Arm → Block) : ↥(Finset.univ.erase a) → Block :=
  B ∘ Subtype.val

def one (a : Arm) (B : Arm → Block) : Unit → Block := fun _ => B a

def slide (B : Arm → Block) (a : Arm) (k : Fin 3) (t : ℕ) : Arm → Block :=
  Function.update B a ((B a).move (Pi.single k (t : ℤ)))

theorem slide_same (B : Arm → Block) (a : Arm) (k : Fin 3) (t : ℕ) :
    slide B a k t a = (B a).move (Pi.single k (t : ℤ)) :=
  Function.update_self _ _ _

theorem slide_other {b : Arm} (h : b ≠ a) (B : Arm → Block) (k : Fin 3) (t : ℕ) :
    slide B a k t b = B b :=
  Function.update_of_ne h _ _

theorem erase_product (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Arm)
    (B : Arm → Block) (σ : SpinConfiguration 2) :
    word ν B σ = word ν (rest a B) σ * (B a).value ν σ := by
  unfold word rest
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a),
    Finset.prod_subtype (Finset.univ.erase a) (p := fun x => x ∈ Finset.univ.erase a)
      (fun _ => Iff.rfl)]
  rfl

theorem slide_product (hν : IsFreeBoundaryState betaChi ν) (a : Arm)
    (B : Arm → Block) (σ : SpinConfiguration 2) (k : Fin 3) (t : ℕ) :
    word ν (slide B a k t) σ =
      word ν (rest a B) σ * (B a).value ν (moveSpin (Pi.single k (t : ℤ)) σ) := by
  rw [erase_product ν a,slide_same,Block.value_move hν]
  have he : rest a (slide B a k t) = rest a B := by
    funext b
    exact slide_other (Finset.mem_erase.mp b.property).1 B k t
  rw [he]

structure Split (n d : ℕ) (a q : Arm) (u : ℤ) (B : Arm → Block) : Prop where
  spaced : Spaced n d B
  center : (↑(n / 4) : ℤ) + 2 * d ≤ u
  edge : u + d ≤ 8 * (n : ℤ)
  left : ∀ b, b ≠ a → ∀ x ∈ (B b).sites, coord q x ≤ u - 2 * d
  right : ∀ x ∈ (B a).sites, u + 2 * d ≤ coord q x

namespace Split

variable (H : Split n d a q u B)
include H

theorem residual_frame : Frame n d q.1 (sign q (u - d)) (!q.2) (rest a B) Unit := by
  refine ⟨H.spaced.restrict Subtype.val Subtype.val_injective,?_,?_,?_⟩
  · have hc := H.center
    have he := H.edge
    unfold sign
    rw [abs_le]
    split <;> omega
  · intro b x hx
    have hh := H.left b.val (Finset.mem_erase.mp b.property).1 x hx
    cases hb : q.2 <;> simp [away,sign,coord,hb] at hh ⊢ <;> omega
  · intro _
    have hc := H.center
    cases hb : q.2 <;> simp [away,sign,hb] <;> omega

theorem moving_frame : Frame n d q.1 (sign q (u + d)) q.2 (one a B) Empty := by
  refine ⟨H.spaced.restrict (fun _ : Unit => a) (fun _ _ _ => Subsingleton.elim _ _),?_,?_,?_⟩
  · have hc := H.center
    have he := H.edge
    unfold sign
    rw [abs_le]
    split <;> omega
  · intro _ x hx
    have hh := H.right x hx
    cases hb : q.2 <;> simp [away,sign,coord,hb] at hh ⊢ <;> omega
  · exact fun e => e.elim

theorem residual_depends (ν : ProbabilityMeasure (SpinConfiguration 2))
    {Z : Observable} {r : ℕ} (hz : DependsOn Z (box r : Set Site)) (hr : r ≤ n / 4) :
    DependsOn (fun σ => Z σ * word ν (rest a B) σ) {x | coord q x ≤ u - 2 * d} := by
  have hs : (box r : Set Site) ⊆ {x | coord q x ≤ u - 2 * d} := by
    intro x hx
    have he := (Pressure.box_mem_iff _ _).mp hx q.1
    have hc := H.center
    change coord q x ≤ _
    unfold coord
    split <;> omega
  have hw : DependsOn (word ν (rest a B)) {x | coord q x ≤ u - 2 * d} :=
    depends_word ν _ fun b => H.left b.val (Finset.mem_erase.mp b.property).1
  intro σ τ hh
  exact congrArg₂ (· * ·) (hz.mono hs hh) (hw hh)

theorem moving_depends (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn ((B a).value ν) {x | u + 2 * d ≤ coord q x} :=
  ((B a).depends_value ν).mono (fun x hx => H.right x hx)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
