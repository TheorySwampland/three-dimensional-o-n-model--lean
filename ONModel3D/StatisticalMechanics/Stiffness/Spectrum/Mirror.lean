module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Block
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Tilt

/-! A mirror of the turned plane at the sites with a negative sign gives all
sites the same angle. The potential only changes on bonds between opposite
signs, so the layer norm changes by a factor of their number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open FixedCenter.Large.Charge PhaseDiagram
open FixedCenter.Large.Cylinder (mirror mirror_self mirror_other)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

/-- A mirror reverses the angle of the plane. -/
theorem link_mirror (hij : i ≠ j) (t : ℂ) (x y : SpinSpace N) :
    (plane hij).turn.link (-t) (mirror j x) (mirror j y) = (plane hij).turn.link t x y := by
  rw [plane_link, plane_link, (mirror j).inner_map_map, mirror_self, mirror_self,
    mirror_other hij, mirror_other hij, Complex.cosh_neg, Complex.sinh_neg]
  push_cast
  ring

variable {B E : Type*} [Fintype B] [Fintype E]

/-- The mirror at the sites with a negative sign. -/
def align (j : Fin N) (s : B → ℝ) (x : B) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  if s x = 1 then LinearIsometryEquiv.refl ℝ _ else mirror j

/-- Signs in the angles are moved into the potential. -/
theorem level_align (β : ℝ) (hij : i ≠ j) {s : B → ℝ} (hs : ∀ x, s x = 1 ∨ s x = -1) (η : ℝ)
    (V : C(B → Spin N, ℝ)) :
    level β (fun _ => (plane hij).turn) (fun x => s x * η) V =
      level β (fun _ => (plane hij).turn) (fun _ => η) (turnPotential (align j s) V) := by
  unfold level
  rw [← top_pull (rotateLayer (align j s)) (rotateLayer_preserving _) (transfer V (expKernel
    (exponent β (fun _ => (plane hij).turn) fun x => ((s x * η : ℝ) : ℂ)))), pull_transfer]
  congr 2
  ext p
  change Complex.exp (β * ∑ x, (plane hij).turn.link ((s x * η : ℝ) : ℂ)
    (align j s x (p.1 x).val) (align j s x (p.2 x).val)) =
      Complex.exp (β * ∑ x, (plane hij).turn.link (η : ℂ) (p.1 x).val (p.2 x).val)
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases hs x with h | h
  · rw [align, ite_eq_left h, h, one_mul]
    rfl
  · rw [align, ite_eq_right (by rw [h]; norm_num), h, neg_one_mul, Complex.ofReal_neg]
    exact link_mirror hij _ _ _

/-- The norm with signs exceeds the norm without signs at most by the bonds
between opposite signs. -/
theorem level_sign_le {β : ℝ} (hβ : 0 ≤ β) (hij : i ≠ j) {s : B → ℝ}
    (hs : ∀ x, s x = 1 ∨ s x = -1) (η : ℝ) (u v : E → B) :
    level β (fun _ => (plane hij).turn) (fun x => s x * η) (bondPotential N β u v) ≤
      Real.exp (2 * β * ∑ e, if s (u e) = s (v e) then (0:ℝ) else 1) *
        level β (fun _ => (plane hij).turn) (fun _ => η) (bondPotential N β u v) := by
  rw [level_align β hij hs]
  refine level_potential_le _ _ fun σ => ?_
  change β * ∑ e, ⟪align j s (u e) (σ (u e)).val, align j s (v e) (σ (v e)).val⟫_ℝ ≤
    β * ∑ e, ⟪(σ (u e)).val, (σ (v e)).val⟫_ℝ + 2 * β * ∑ e, _
  rw [mul_comm 2 β, mul_assoc β 2, ← mul_add, Finset.mul_sum _ _ (2:ℝ), ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hβ
  by_cases h : s (u e) = s (v e)
  · have ha : align j s (u e) = align j s (v e) := by rw [align, align, h]
    rw [ite_eq_left h, mul_zero, add_zero, ha, LinearIsometryEquiv.inner_map_map]
  · rw [ite_eq_right h, mul_one]
    have h1 := (abs_le.mp (abs_real_inner_le_norm (align j s (u e) (σ (u e)).val)
      (align j s (v e) (σ (v e)).val))).2
    have h2 := (abs_le.mp (abs_real_inner_le_norm (σ (u e)).val (σ (v e)).val)).1
    have hn (x : B) : ‖(σ x).val‖ = 1 := norm_eq_of_mem_sphere _
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hn, hn] at h1
    rw [hn, hn] at h2
    linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
