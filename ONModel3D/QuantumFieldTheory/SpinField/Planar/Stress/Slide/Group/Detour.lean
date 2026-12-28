module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Layout

/-!
# The last arm moves twice

First use the low vertical gap to send the remaining arm to the right.
The new horizontal gap permits the final upward move. The marked
insertion and all five other blocks stay fixed throughout.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

def right : Arm := (0,true)

variable {n d t s : ℕ} {B : Arm → Block}

namespace Layout

variable (H : Layout n d ∅ B)
include H

theorem bottom_split : Split n d bottom bottom (level n d) B := by
  refine ⟨H.spaced,H.size.center,H.size.edge,?_,fun x hx => (H.low x hx).2⟩
  intro b hb x hx
  have hh := H.high b (Finset.notMem_empty _) hb x hx
  change -x 2 ≤ _
  unfold level
  omega

theorem detour_split (ht : 10*n ≤ t ∧ t ≤ 11*n) :
    Split n d bottom right (4 * (n : ℤ)) (slide B bottom 0 t) := by
  have hspace := H.bottom_split.slide_spaced (by decide : bottom.1 ≠ 0)
    (fun x hx => H.horizontal bottom x hx 0 (by decide)) ht
  have hd := H.size.small
  refine ⟨hspace,by omega,by omega,?_,?_⟩
  · intro b hb x hx
    have h := abs_le.mp (H.horizontal b x (slide_rest hb hx) 0 (by decide))
    change x 0 ≤ _
    omega
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := slide_site hx
    have h := abs_le.mp (H.horizontal bottom y hy 0 (by decide))
    change _ ≤ ((Pi.single (0 : Fin 3) (t : ℤ) : Site) + y) 0
    rw [Pi.add_apply,Pi.single_eq_same]
    omega

private theorem low_detour (t : ℕ) :
    ∀ x ∈ (slide B bottom 0 t bottom).sites, |x 2| ≤ (n : ℤ) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := slide_site hx
  rw [Pi.add_apply,Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),zero_add]
  exact (H.low y hy).1

theorem final_frame (ht : 10*n ≤ t ∧ t ≤ 11*n) (hs : 10*n ≤ s ∧ s ≤ 11*n) :
    Frame n d 2 (n / 4 : ℕ) true (slide (slide B bottom 0 t) bottom 2 s) Empty := by
  have hspace := (H.detour_split ht).slide_spaced (by decide : right.1 ≠ 2)
    (H.low_detour t) hs
  have hd := H.size.small
  have hd₀ := H.size.pos
  refine ⟨hspace,?_,?_,fun e => e.elim⟩
  · rw [abs_le]
    omega
  intro b x hx
  change (↑(n / 4) : ℤ) + d ≤ x 2
  by_cases hb : b = bottom
  · subst b
    obtain ⟨y,hy,rfl⟩ := slide_site hx
    have h := abs_le.mp (H.low_detour t _ hy)
    rw [Pi.add_apply,Pi.single_eq_same]
    omega
  have hh := H.high b (Finset.notMem_empty _) hb x (slide_rest hb (slide_rest hb hx))
  omega

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
