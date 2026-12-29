module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Energy

/-! # Signed permutations of the two plane coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy

variable {b d : ℕ+}

/-- A permutation of the plane coordinates followed by a choice of signs. -/
def changeSite (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool) (z : Sweep.Site) (j : Fin 2) : ℤ :=
  if σ j then -(z (e j)) else z (e j)

theorem changeSite_add (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool) (z w : Sweep.Site) :
    changeSite e σ (z + w) = changeSite e σ z + changeSite e σ w := by
  funext j
  by_cases h : σ j <;> simp [changeSite, h, add_comm]

theorem changeSite_step (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool) (j : Fin 2) :
    changeSite e σ (edgeStep j) =
      if σ (e.symm j) then -edgeStep (e.symm j) else edgeStep (e.symm j) := by
  funext k
  by_cases hk : k = e.symm j
  · subst k
    by_cases h : σ (e.symm j) <;> simp [changeSite, edgeStep, h]
  · have he : e k ≠ j := fun h => hk (e.injective (h.trans (e.apply_symm_apply j).symm))
    by_cases h : σ (e.symm j) <;>
      simp [changeSite, edgeStep, h, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne he]

/-- The image of a positive lattice step in a signed periodic section. -/
def orientedStep (b d : ℕ+) (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool) (j : Fin 2) :
    Flat.Section b d :=
  if σ (e.symm j) then -sectionStep b d (e.symm j) else sectionStep b d (e.symm j)

private theorem sectionAt_sub_step (a : Flat.Section b d) (z : Sweep.Site) (j : Fin 2) :
    sectionAt a (z - edgeStep j) = sectionAt a z - sectionStep b d j := by
  apply eq_sub_of_add_eq
  rw [← sectionAt_step, sub_add_cancel]

theorem sectionAt_change_step (a : Flat.Section b d) (e : Fin 2 ≃ Fin 2) (σ : Fin 2 → Bool)
    (z : Sweep.Site) (j : Fin 2) :
    sectionAt a (changeSite e σ (z + edgeStep j)) =
      sectionAt a (changeSite e σ z) + orientedStep b d e σ j := by
  rw [changeSite_add, changeSite_step, orientedStep]
  by_cases h : σ (e.symm j)
  · rw [ite_eq_left h, ite_eq_left h, ← sub_eq_add_neg, ← sub_eq_add_neg, sectionAt_sub_step]
  · rw [ite_eq_right h, ite_eq_right h, sectionAt_step]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
