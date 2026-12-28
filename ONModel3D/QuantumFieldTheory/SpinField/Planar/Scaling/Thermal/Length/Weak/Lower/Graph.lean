module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Short

/-! The local lower row estimate persists under arbitrary
identifications provided the tested cube has its initial radii.
Both free boxes and the contracted exterior block are covered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical Arrival NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Chain.Signed (environment)

namespace Lower

variable {V I E : Type} [Fintype V] [Fintype I] [Fintype E]

theorem contracted (G : Bridge.Graph V E) (π : V → I) (q : I → ℝ) (i j : V) :
    response G (q ∘ π) i j ≤ response (Ring.identify G π) q (π i) (π j) := by
  have h := Ring.Lattice.Certificate.fourier_identify (environment G (q ∘ π)) π i j 1
  rw [pow_one,pow_one] at h
  rw [response,response]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable {β : ℝ} {s B N : ℕ} {z : Site}

theorem near (hβ : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (π : ↥(box N) → I) (q : I → ℝ) (hc : Linear.Clear (q ∘ π) z (4*s))
    (i : Site) (hi : ‖i‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ)) (v : Site) (hv : v ∈ box (s/B)) :
    spinTwoPoint (XY.freeState β) v ≤
      response (Ring.identify (freeGraph hβ.1.le (box N)) π) q
        (π (place N z i)) (π (place N z (i+v))) + 12 * axial (XY.freeState β) s := by
  have hx : i ∈ box (3*s) := by
    rw [mem_box_norm]
    push_cast
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hi
  have h₀ : 6*(s/B) ≤ s :=
    (Nat.mul_le_mul_right _ hB).trans (Nat.mul_div_le s B)
  have h₁ (w : Site) (hw : w ∈ box (3*s)) : z+w ∈ box N :=
    hc.room _ (Cut.box_subset (by omega) hw)
  have h₂ := place_eq h₁ i hx
  have h₃ := place_eq h₁ (i+v) (room hi hv)
  have h₄ : Linear.Clear (q ∘ π) (z+i) s :=
    hc.shift ((add_le_add (mem_box_norm.mp hx) (le_refl (s:ℝ))).trans
      (by exact_mod_cast (show 3*s+s ≤ 4*s by omega)))
  have h₅ : cube (z+i) (3*(s/B)) (place N z i) := by
    rw [cube,h₂,sub_self]
    simp [mem_box_norm]
  have h₆ : cube (z+i) (3*(s/B)) (place N z (i+v)) := by
    rw [cube,h₃,← add_assoc,add_sub_cancel_left]
    exact Cut.box_subset (show s/B ≤ 3*(s/B) by omega) hv
  have hh := Interior.residual hβ h₄ _ _ h₅ h₆ h₀
  rw [h₂,h₃,← add_assoc,add_sub_cancel_left] at hh
  exact hh.trans (add_le_add (contracted _ π q _ _) le_rfl)

end Lower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
