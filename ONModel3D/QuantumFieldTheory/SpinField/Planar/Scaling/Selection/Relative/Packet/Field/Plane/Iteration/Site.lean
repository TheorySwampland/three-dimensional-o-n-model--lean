module

public import ONModel3D.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Sum

/-! Index a lattice point by its level and two planar coordinates. The product parametrization respects addition and the maximum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

def site (m : ℤ) (y : Fin 2 → ℤ) : Site := Fin.cons m y

def siteEquiv : ℤ × (Fin 2 → ℤ) ≃ Site := Fin.consEquiv (fun _ : Fin 3 => ℤ)

theorem siteEquiv_apply (m : ℤ) (y : Fin 2 → ℤ) : siteEquiv (m,y) = site m y := rfl

@[simp] theorem site_head (m : ℤ) (y : Fin 2 → ℤ) : site m y 0 = m := rfl

@[simp] theorem site_tail (m : ℤ) (y : Fin 2 → ℤ) (i : Fin 2) :
    site m y i.succ = y i := by simp [site]

theorem site_add (m n : ℤ) (y z : Fin 2 → ℤ) :
    site (m+n) (y+z) = site m y + site n z := by
  funext i
  cases i using Fin.cases <;> simp

theorem site_sub (m n : ℤ) (y z : Fin 2 → ℤ) :
    site (m-n) (y-z) = site m y - site n z := by
  funext i
  cases i using Fin.cases <;> simp

@[simp] theorem site_zero : site 0 0 = 0 := by
  funext i
  cases i using Fin.cases <;> simp

theorem site_norm (m : ℤ) (y : Fin 2 → ℤ) : ‖site m y‖ = max ‖m‖ ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    cases i using Fin.cases with
    | zero => exact le_max_left _ _
    | succ i => rw [site_tail]; exact (norm_le_pi_norm y i).trans (le_max_right _ _)
  refine max_le (norm_le_pi_norm (site m y) 0) ?_
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    rw [← site_tail m y i]
    exact norm_le_pi_norm (site m y) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
