module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Aperture
public import StressTensor.Primary.Cocycle

/-! All axial and transverse dyads follow by tracelessness from the
radial shear comparison. This is the axial part of the Ising inversion
argument with arbitrary XY labels in the spectator list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open StressTensor.Primary (shear normal_zero)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n : ℕ}
    {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n} {x u v e : Point 2}

private theorem form_law (hg : IsPolarized G) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective (Fin.cons x y)) :
    IsLinearMap ℝ (fun A : Tensor => G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y)) ∧
    G (n + 1) (Fin.cons (.inr 1) l) (Fin.cons x y) = 0 := by
  have h := hg _ (Fin.cons (.inr 1) l) _ hx 0
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  exact ⟨h.1, h.2.2⟩

private theorem same_dyad (hu : radius u = 1) (he : radius e = 1) (h : ∃ a : ℝ, u = a • e) :
    vecMulVec u u = vecMulVec e e := by
  obtain ⟨a, rfl⟩ := h
  have h₁ : a * a = 1 := by
    have hh := radius_sq (a • e)
    rw [hu, one_pow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← radius_sq, he, one_pow, mul_one] at hh
    exact hh.symm
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, h₁, one_smul]

theorem axial_local
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hg : IsPolarized G) (hr : Regular G) (hsp : HasPointSplitting G Δ B)
    (ha : AngularOn G Δ l y)
    (ha' : AngularOn G Δ (reflected l y) (inversion ∘ y))
    (hm : SmallOn G Δ (reflected l y) (inversion ∘ y))
    (hx : Function.Injective (Fin.cons x y)) (hx0 : x ≠ 0) (hy : ∀ i, y i ≠ 0)
    (he : radius e = 1) (hor : (∃ s : ℝ, x = s • e) ∨ x ⬝ᵥ e = 0) :
    G (n + 1) (Fin.cons (.inr (vecMulVec e e)) (reflected l y))
        (Fin.cons (inversion x) (inversion ∘ y)) =
      radius x ^ 6 * factor Δ l y * G (n + 1) (Fin.cons (.inr (vecMulVec e e)) l) (Fin.cons x y) := by
  let u := (radius x)⁻¹ • x
  have hrx := radius_pos hx0
  have hu : radius u = 1 := by
    rw [show u = _ from rfl, radius_smul (inv_pos.mpr hrx).le, inv_mul_cancel₀ hrx.ne']
  obtain ⟨hF, ht⟩ := form_law hg l hx
  obtain ⟨hF', ht'⟩ := form_law hg (reflected l y) (injective_inversion hx)
  let L : Tensor →ₗ[ℝ] ℝ :=
    IsLinearMap.mk' _ hF' - (radius x ^ 6 * factor Δ l y) • IsLinearMap.mk' _ hF
  have hL : L 1 = 0 := by
    change G (n + 1) (Fin.cons (.inr 1) (reflected l y))
        (Fin.cons (inversion x) (inversion ∘ y)) - radius x ^ 6 * factor Δ l y *
        G (n + 1) (Fin.cons (.inr 1) l) (Fin.cons x y) = 0
    rw [ht, ht', mul_zero, sub_zero]
  have h₀ : ((radius x)⁻¹)⁻¹ • u = x := by
    unfold u
    rw [inv_inv, smul_inv_smul₀ hrx.ne']
  have h₁ : (radius x)⁻¹ • u = inversion x := by
    rw [← inv_ray (inv_pos.mpr hrx) hu, h₀]
  have hzero (v : Point 2) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0) : L (shear u v) = 0 := by
    have hsep : Function.Injective (Fin.cons (((radius x)⁻¹)⁻¹ • u) y) := h₀.symm ▸ hx
    have h := axial_shear_local ih hr hsp ha ha' hm (inv_pos.mpr hrx) hu hv hd hsep hy
    rw [h₁, h₀, inv_inv] at h
    exact sub_eq_zero.mpr h
  have hn := normal_zero L hL hu hzero
  have hfinal : L (vecMulVec e e) = 0 := by
    rcases hor with ⟨a, hax⟩ | hd
    · rw [← same_dyad hu he ⟨(radius x)⁻¹ * a, by
        unfold u; rw [← smul_smul, ← hax]⟩]
      exact hn
    · have hd' : u ⬝ᵥ e = 0 := by unfold u; rw [smul_dotProduct, hd, smul_zero]
      have h := hzero e he hd'
      rw [shear, map_sub, hn, zero_sub, neg_eq_zero] at h
      exact h
  exact sub_eq_zero.mp hfinal

theorem axial_on
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hg : IsPolarized G) (hr : Regular G) (hsp : HasPointSplitting G Δ B)
    (ha : Angular G Δ) (hm : SmallOn G Δ (reflected l y) (inversion ∘ y))
    (hx : Function.Injective (Fin.cons x y)) (hx0 : x ≠ 0) (hy : ∀ i, y i ≠ 0)
    (he : radius e = 1) (hor : (∃ s : ℝ, x = s • e) ∨ x ⬝ᵥ e = 0) :
    G (n + 1) (Fin.cons (.inr (vecMulVec e e)) (reflected l y))
        (Fin.cons (inversion x) (inversion ∘ y)) =
      radius x ^ 6 * factor Δ l y * G (n + 1) (Fin.cons (.inr (vecMulVec e e)) l) (Fin.cons x y) :=
  axial_local ih hg hr hsp (ha _ _ _) (ha _ _ _) hm hx hx0 hy he hor

theorem axial
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hg : IsPolarized G) (hr : Regular G) (hsp : HasPointSplitting G Δ B)
    (ha : Angular G Δ) (hm : Small G Δ)
    (hx : Function.Injective (Fin.cons x y)) (hx0 : x ≠ 0) (hy : ∀ i, y i ≠ 0)
    (he : radius e = 1) (hor : (∃ s : ℝ, x = s • e) ∨ x ⬝ᵥ e = 0) :
    G (n + 1) (Fin.cons (.inr (vecMulVec e e)) (reflected l y))
        (Fin.cons (inversion x) (inversion ∘ y)) =
      radius x ^ 6 * factor Δ l y * G (n + 1) (Fin.cons (.inr (vecMulVec e e)) l) (Fin.cons x y) :=
  axial_on ih hg hr hsp ha (hm _ _ _) hx hx0 hy he hor

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
