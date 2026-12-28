module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Slice
public import StressTensor.Primary.Cocycle.End

/-! Exact inversion along a radial and a transverse direction. The
relative aperture is shared by both pairs. Their image centers shift
in opposite directions along the ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open StressTensor.Primary (shear wide same)
open StressTensor.Primary.Cocycle (axis_end side_end)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n : ℕ}
    {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n} {x u v : Point 2} {s : ℝ}

private theorem pair_image
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    {h : ℝ} (hu : radius u = 1) (hh : 0 < h) (hy : ∀ j, y j ≠ 0)
    (hd : Function.Injective (Fin.cons (x + h • u) (Fin.cons (x - h • u) y)))
    (z e : Point 2) (r : ℝ) (hl : inversion (x + h • u) = z + r • e)
    (hr : inversion (x - h • u) = z - r • e)
    (hc : radius (x + h • u) * radius (x - h • u) * r = h) :
    pair G Δ (reflected l y) (inversion ∘ y) z e r = factor Δ l y * pair G Δ l y x u h := by
  have hp : x + h • u ≠ 0 := by
    intro he
    rw [he, show radius 0 = 0 by simp [radius], zero_mul, zero_mul] at hc
    exact hh.ne hc
  have hm : x - h • u ≠ 0 := by
    intro he
    rw [he, show radius 0 = 0 by simp [radius], mul_zero, zero_mul] at hc
    exact hh.ne hc
  have hw : width x u h = r := by
    rw [width, div_eq_iff (product_pos hp hm).ne', mul_comm]
    exact hc.symm
  have hl' := (endpoint_plus hu hp hm).symm.trans hl
  have hr' := (endpoint_minus hu hp hm).symm.trans hr
  rw [← normalized_pair ih hu hh hp hm hy hd]
  simp only [pair, hl', hr']
  rw [hw]

theorem wide_identity
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (hx : Function.Injective (Fin.cons (s⁻¹ • u) y)) (hy : ∀ j, y j ≠ 0) (B : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      wide (reading G Δ B (reflected l y) (inversion ∘ y) u u)
        (reading G Δ B (reflected l y) (inversion ∘ y) u v) s t =
      factor Δ l y * same (reading G Δ B l y u (-u)) (reading G Δ B l y u v) s⁻¹ t := by
  have hm := UniqueCFT.tendsto_pos_mul_zero (inv_pos.mpr hs)
  have hn := (radius_neg u).trans hu
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), hm.eventually (eventually_pair hx hn),
    hm.eventually (eventually_pair hx hv)] with t ht h₁ h₂
  obtain ⟨hl, hr, hc⟩ := axis_end hs ht.1 ht.2 hu
  obtain ⟨hl', hr', hc'⟩ := side_end hs ht.1 hu hv hd
  have hₐ := pair_image ih hn (mul_pos (inv_pos.mpr hs) ht.1) hy h₁
    ((s / (1 - t ^ 2)) • u) u (s / (1 - t ^ 2) * t) hl hr hc
  have hᵦ := pair_image ih hv (mul_pos (inv_pos.mpr hs) ht.1) hy h₂
    ((s / (1 + t ^ 2)) • u) v (s / (1 + t ^ 2) * t) hl' hr' hc'
  simp only [wide, same, reading, hₐ, hᵦ]
  ring

theorem wide_limit_on
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hsp : HasPointSplitting G Δ B) (ha : AngularOn G Δ l y)
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (hx : Function.Injective (Fin.cons (s⁻¹ • u) y)) (hy : ∀ j, y j ≠ 0) :
    Tendsto (wide (reading G Δ B (reflected l y) (inversion ∘ y) u u)
        (reading G Δ B (reflected l y) (inversion ∘ y) u v) s) (𝓝[>] 0)
      (𝓝 (factor Δ l y * ((s⁻¹) ^ 3 *
        G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons (s⁻¹ • u) y)))) := by
  have ht := reading_same_on hsp ha (inv_pos.mpr hs) hx ((radius_neg u).trans hu) hv
  have hsh : shear (-u) v = shear u v := by
    ext i j
    simp [shear, Matrix.vecMulVec_apply]
  rw [hsh] at ht
  exact (ht.const_mul (factor Δ l y)).congr'
    ((wide_identity ih hs hu hv hd hx hy B).mono fun _ h => h.symm)

theorem wide_limit
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hsp : HasPointSplitting G Δ B) (ha : Angular G Δ)
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (hx : Function.Injective (Fin.cons (s⁻¹ • u) y)) (hy : ∀ j, y j ≠ 0) :
    Tendsto (wide (reading G Δ B (reflected l y) (inversion ∘ y) u u)
        (reading G Δ B (reflected l y) (inversion ∘ y) u v) s) (𝓝[>] 0)
      (𝓝 (factor Δ l y * ((s⁻¹) ^ 3 *
        G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons (s⁻¹ • u) y)))) :=
  wide_limit_on ih hsp (ha _ _ _) hs hu hv hd hx hy

theorem inv_ray (hs : 0 < s) (hu : radius u = 1) : inversion (s⁻¹ • u) = s • u := by
  rw [inversion, radius_smul (inv_pos.mpr hs).le, hu, mul_one, smul_smul]
  congr 1
  field_simp

/-- The two displaced-center limits must equal the common-center
limit. The Baire comparison needs a pointwise o(t) bound only. -/
theorem axial_shear_local
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hr : Regular G) (hsp : HasPointSplitting G Δ B) (ha : AngularOn G Δ l y)
    (ha' : AngularOn G Δ (reflected l y) (inversion ∘ y))
    (hm : SmallOn G Δ (reflected l y) (inversion ∘ y))
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (hx : Function.Injective (Fin.cons (s⁻¹ • u) y)) (hy : ∀ j, y j ≠ 0) :
    G (n + 1) (Fin.cons (.inr (shear u v)) (reflected l y)) (Fin.cons (s • u) (inversion ∘ y)) =
      (s⁻¹) ^ 6 * factor Δ l y *
        G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons (s⁻¹ • u) y) := by
  have hx' := injective_inversion hx
  rw [inv_ray hs hu] at hx'
  have hs₀ : ContinuousAt (fun a : ℝ => a⁻¹ • u) s :=
    (continuousAt_id.inv₀ hs.ne').smul continuousAt_const
  have hs₁ : ContinuousAt (fun a : ℝ => a • u) s := continuousAt_id.smul continuousAt_const
  let L := fun a : ℝ => factor Δ l y * ((a⁻¹) ^ 3 *
      G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons (a⁻¹ • u) y))
  let M := fun a : ℝ => a ^ 3 *
      G (n + 1) (Fin.cons (.inr (shear u v)) (reflected l y)) (Fin.cons (a • u) (inversion ∘ y))
  have hL : ContinuousAt L s := by
    have hh := (head_cont hr hx (Fin.cons (.inr (shear u v)) l)).comp
      (f := fun a : ℝ => a⁻¹ • u) (x := s) hs₀
    exact continuousAt_const.mul (((continuousAt_id.inv₀ hs.ne').pow 3).mul hh)
  have hM : ContinuousAt M s := by
    have hh := (head_cont hr hx' (Fin.cons (.inr (shear u v)) (reflected l y))).comp
      (f := fun a : ℝ => a • u) (x := s) hs₁
    exact (continuousAt_id.pow 3).mul hh
  have he : L s = M s := by
    refine StressTensor.Primary.aperture_comparison hs
      (reading_cont hr hs hx' hu (reflected l y) Δ B)
      (reading_cont hr hs hx' hv (reflected l y) Δ B) hL hM ?_ ?_ ?_
    · filter_upwards [Ioi_mem_nhds hs, hs₀.eventually (eventually_head hx)] with a h₁ h₂
      exact wide_limit_on ih hsp ha h₁ hu hv hd h₂ hy
    · filter_upwards [Ioi_mem_nhds hs, hs₁.eventually (eventually_head hx')] with a h₁ h₂
      exact reading_same_on hsp ha' h₁ h₂ hu hv
    · filter_upwards [Ioi_mem_nhds hs, hs₁.eventually (eventually_head hx')] with a h₁ h₂
      exact reading_small_on hm h₁ h₂ hu B
  dsimp only [L, M] at he
  field_simp at he ⊢
  linarith

theorem axial_shear_on
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hr : Regular G) (hsp : HasPointSplitting G Δ B) (ha : Angular G Δ) (hm : SmallOn G Δ (reflected l y) (inversion ∘ y))
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (hx : Function.Injective (Fin.cons (s⁻¹ • u) y)) (hy : ∀ j, y j ≠ 0) :
    G (n + 1) (Fin.cons (.inr (shear u v)) (reflected l y)) (Fin.cons (s • u) (inversion ∘ y)) =
      (s⁻¹) ^ 6 * factor Δ l y *
        G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons (s⁻¹ • u) y) :=
  axial_shear_local ih hr hsp (ha _ _ _) (ha _ _ _) hm hs hu hv hd hx hy

theorem axial_shear
    (ih : ∀ i : Fin 2, Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hr : Regular G) (hsp : HasPointSplitting G Δ B) (ha : Angular G Δ) (hm : Small G Δ)
    (hs : 0 < s) (hu : radius u = 1) (hv : radius v = 1) (hd : u ⬝ᵥ v = 0)
    (hx : Function.Injective (Fin.cons (s⁻¹ • u) y)) (hy : ∀ j, y j ≠ 0) :
    G (n + 1) (Fin.cons (.inr (shear u v)) (reflected l y)) (Fin.cons (s • u) (inversion ∘ y)) =
      (s⁻¹) ^ 6 * factor Δ l y *
        G (n + 1) (Fin.cons (.inr (shear u v)) l) (Fin.cons (s⁻¹ • u) y) :=
  axial_shear_on ih hr hsp ha (hm _ _ _) hs hu hv hd hx hy

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
