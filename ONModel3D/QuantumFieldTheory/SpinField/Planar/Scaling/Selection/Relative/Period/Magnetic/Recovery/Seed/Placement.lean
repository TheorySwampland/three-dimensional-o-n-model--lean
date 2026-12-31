module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Comparison

/-! Local estimates use only the placement of bounded inputs modulo all remote tests. No joint measurability of these inputs is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Local.Grid (selected tile point cover step)
open scoped Topology Classical symmDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Point 2)} {a b C : ℝ}


open Local.Grid

def onRegion (f : S → E) (x : Point 2) := if hx : x ∈ S then f ⟨x,hx⟩ else 0

omit [NormedSpace ℝ E] in
theorem onRegion_apply (f : S → E) (x : Point 2) (hx : x ∈ S) :
    onRegion f x = f ⟨x,hx⟩ := dite_eq_left hx

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : ℝ}

theorem placed_bound (P : I → E →L[ℝ] ℝ) (G : X →L[ℝ] E) (R : X →L[ℝ] X)
    (hg : ‖G‖ ≤ C) (x : X) (hx : ‖x‖ ≤ D) {z : E}
    (hz : ∀ i, P i z = P i (G (R x))) :
    ‖view P z‖ ≤ C * D * ‖R‖ := by
  refine view_le P hz ((G.le_opNorm _).trans ?_)
  rw [mul_assoc,mul_comm D]
  exact mul_le_mul hg ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hg)

variable [CompleteSpace E] {p : ℕ} {γ : ℝ}

theorem place_grid (P : I → E →L[ℝ] ℝ)
    (h : Regular S) (hb : 1 < b) (hg : 0 < γ) (hp : b^3 < γ^p)
    {R : ℕ → X →L[ℝ] X} (hr : ∀ j, ‖R j‖ ≤ C * (γ⁻¹)^j)
    (L : ℕ) (G : S → X →L[ℝ] E) (f : S → E) (g : ℕ → Site → E) (t : E)
    {C₀ C₁ C₂ : ℝ} (hD : 0 ≤ D) (hG : ∀ y, ‖G y‖ ≤ D)
    (hc₁ : 0 ≤ C₁) (hc₂ : 0 ≤ C₂) (hf : ∀ y, ‖f y‖ ≤ C₀)
    (ho : ∀ n : ℕ, ∀ y z : S, ‖y.val-z.val‖ ≤ (b^(n+L))⁻¹ →
      ∃ x, ‖x‖ ≤ C₁ ∧ ∀ i, P i ((((b^(n+L))⁻¹)^3) • (f y - f z)) = P i (G y (R (p*n) x)))
    (hi : ∀ n : ℕ, ∀ j : Site, ∀ y : S, y.val = point ((b^(n+L))⁻¹) j →
      ∃ x, ‖x‖ ≤ C₂ ∧ ∀ i, P i (g (n+L) j - (((b^(n+L))⁻¹)^3) • f y) = P i (G y (R (p*n) x)))
    (ht : ∀ i, P i t = ∫ y in S, P i (onRegion f y)) :
    Small (unseen P) (fun n => (∑ i ∈ selected ((b^n)⁻¹) S, g n i) - t) := by
  have h₀ := zero_lt_one.trans hb
  refine comparison P h hb hg hp hr L (onRegion f) g t (mul_nonneg hD hc₁)
    (mul_nonneg hD hc₂) (C₀ := C₀) ?_ ?_ ?_ ht
  · intro y hy
    rw [onRegion_apply _ _ hy]
    exact hf _
  · intro n y hy z hz hd
    obtain ⟨x,hx,he⟩ := ho n ⟨y,hy⟩ ⟨z,hz⟩ hd
    rw [onRegion_apply _ _ hy,onRegion_apply _ _ hz,← norm_smul_of_nonneg (show 0 ≤ ((b^(n+L))⁻¹)^3 by positivity),
      ← map_smul]
    exact placed_bound P _ _ (hG _) x hx he
  · intro n j hj
    have hy := (mem_selected h.bounded (by positivity)).mp hj
    obtain ⟨x,hx,he⟩ := hi n j ⟨_,hy⟩ rfl
    rw [onRegion_apply _ _ hy]
    exact placed_bound P _ _ (hG _) x hx he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
