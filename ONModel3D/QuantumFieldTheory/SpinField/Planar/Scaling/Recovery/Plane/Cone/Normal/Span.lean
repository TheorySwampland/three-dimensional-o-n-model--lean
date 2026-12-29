module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal

/-! It suffices to control the powers on generators of a dense
complex subspace. Each finite linear combination retains a power bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E}

theorem normal_bound_of_span {R : ℝ} {D : Set E} (hB : IsStarNormal B) (hR : 0 < R)
    (hD : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (h : ∀ x ∈ D, ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ‖(B^m) x‖^2 ≤ C * R^(2*m)) :
    ‖B‖ ≤ R := by
  refine normal_norm_bound hB hR (Submodule.dense_iff_topologicalClosure_eq_top.mpr hD) ?_
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, Eventually.of_forall fun m => by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨C, hC⟩ := ihx
    obtain ⟨K, hK⟩ := ihy
    refine ⟨2 * (C+K), ?_⟩
    filter_upwards [hC, hK] with m hCm hKm
    rw [map_add]
    calc
      _ ≤ (‖(B^m) x‖ + ‖(B^m) y‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ ≤ 2 * (‖(B^m) x‖^2 + ‖(B^m) y‖^2) := add_sq_le
      _ ≤ 2 * (C+K) * R^(2*m) := by
        rw [mul_assoc, add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add hCm hKm) zero_le_two
  | smul c x _ ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨‖c‖^2*C, hC.mono fun m hm => ?_⟩
    rw [map_smul, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
