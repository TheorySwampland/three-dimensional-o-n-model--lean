module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Bracket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Scale

/-!
# Centering and rescaling one magnetic point

The reciprocal cutoff width sends every other point outside the unit
sphere. The shell four levels below the cutoff becomes the fixed shell
of index four.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.RadialBridge

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress.Geometry
open Critical.Interaction hiding radius
open Insertion.Radial (Good inv_injective inv_ne inv_radius inv_twice dilate_spin reindex spin through)
open scoped Topology ContDiff


variable {n j : ℕ} {y : Config 2 (n + 1)} {v : Point 2}

def magnify (j : ℕ) := (width j)⁻¹

theorem magnify_pos (j : ℕ) : 0 < magnify j := inv_pos.mpr (width_pos j)

theorem magnify_width (j : ℕ) : magnify j * width (j + 4) = width 4 := by
  unfold magnify width
  rw [pow_add, inv_inv]
  field_simp

def exterior (j : ℕ) (i : Fin (n + 1)) (y : Config 2 (n + 1)) : Config 2 n :=
  magnify j • recenter i y

theorem exterior_injective (hy : Function.Injective y) (j : ℕ) (i : Fin (n + 1)) :
    Function.Injective (exterior j i y) := by
  intro a b hab
  exact (Fin.cons_injective_iff.mp (recenter_distinct hy i)).2
    (smul_right_injective _ (magnify_pos j).ne' hab)

theorem exterior_outside (hy : Apart j y) (i : Fin (n + 1)) (a : Fin n) :
    1 < radius (exterior j i y a) := by
  let σ := Equiv.swap 0 i
  have hne : σ a.succ ≠ i := by
    have hi : σ 0 = i := Equiv.swap_apply_left _ _
    exact fun he => Fin.succ_ne_zero a (σ.injective (he.trans hi.symm))
  have hd := hy _ _ hne
  rw [dist_eq_norm] at hd
  have hsmall : width j < radius (recenter i y a) := by
    change width j < radius (y (σ a.succ) - y i)
    exact (show width j < ‖y (σ a.succ) - y i‖ by linarith [width_pos j]).trans_le
      (UniqueCFT.norm_le_euclidean_radius _)
  rw [exterior, Pi.smul_apply, radius_smul (magnify_pos j).le, magnify,
    inv_mul_eq_div, one_lt_div (width_pos j)]
  exact hsmall

theorem radial_good (hy : Apart j y) (i : Fin (n + 1)) :
    Good (inversion ∘ exterior j i y) := by
  have hn (a : Fin n) : exterior j i y a ≠ 0 := by
    intro h
    have ha := exterior_outside hy i a
    rw [h] at ha
    norm_num [radius] at ha
  refine ⟨inv_injective.comp (exterior_injective hy.injective _ _),
    fun a => inv_ne (hn a), fun a => ?_⟩
  rw [Function.comp_apply, inv_radius (hn a)]
  exact inv_lt_one_of_one_lt₀ (exterior_outside hy i a)

theorem undo_exterior (j : ℕ) (i : Fin (n + 1)) (y : Config 2 (n + 1)) :
    inversion ∘ (inversion ∘ exterior j i y) = exterior j i y :=
  funext fun _ => inv_twice _

theorem distinct_center {i : Fin (n + 1)}
    (hv : Function.Injective (Fin.cons (y i + v) y)) :
    Function.Injective (Fin.cons v (Fin.cons 0 (recenter i y))) := by
  have hy := (Fin.cons_injective_iff.mp hv).2
  refine Fin.cons_injective_iff.mpr ⟨?_, recenter_distinct hy i⟩
  rw [← recenter_eq]
  rintro ⟨a, ha⟩
  apply (Fin.cons_injective_iff.mp hv).1
  refine ⟨Equiv.swap 0 i a, ?_⟩
  change y (Equiv.swap 0 i a) + -y i = v at ha
  rw [← ha, add_comm (y i), add_assoc, neg_add_cancel, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.RadialBridge
end
