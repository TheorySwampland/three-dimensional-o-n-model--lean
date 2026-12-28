module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Maximum

/-! The magnetic norm of any signed combination of diameters is
logarithmically convex in the radius. This includes the high-mode
remainder, so the angular law is needed only on a sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


open Shear (diameter_outer diameter_scale shell_distinct GeometricConvex)
open Insertion.Radial (pairing spin dilate_spin)

variable {ι : Type} [Fintype ι] {s z : ℝ}

private theorem scale_width (hh : 0 < h) (hs : 0 < s) (hz : 0 < z)
    (he : z ^ 2 = h * s) (Δ : ℝ) :
    (h / z) ^ (-((4 : ℕ) : ℝ) * Δ) =
      h ^ (2 * Δ) * s ^ (2 * Δ) * (h ^ (2 * Δ) * h ^ (2 * Δ))⁻¹ := by
  have hscale : (h / z) ^ 2 = h / s := by
    rw [div_pow, he]
    field_simp
  have hp : 0 < h / z := by positivity
  rw [show -((4 : ℕ) : ℝ) * Δ = -(2 * (2 * Δ)) by norm_num; ring, Real.rpow_neg hp.le,
    show (2 : ℝ) * (2 * Δ) = ((2 : ℕ) : ℝ) * (2 * Δ) by norm_num,
    Real.rpow_natCast_mul hp.le]
  rw [hscale, Real.div_rpow hh.le hs.le]
  have hn := (Real.rpow_pos_of_pos hh (2 * Δ)).ne'
  field_simp

theorem paired_two_widths
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) (hs : 0 < s) (s1 : s < 1) (hz : 0 < z)
    (he : z ^ 2 = h * s) (u v : Direction) (i j : Fin 2) :
    h ^ (2 * Δ) * s ^ (2 * Δ) * pairing (magneticExtension K) Δ
      (diameter hh h1 u i) (diameter hs s1 v j) =
        K 4 ![i, i, j, j] ![z⁻¹ • u.val, -(z⁻¹ • u.val), z • v.val, -(z • v.val)] := by
  let a := diameter hh h1 u i
  let b := diameter hs s1 v j
  have ha {α : Type} (a b c d : α) : Fin.append ![a, b] ![c, d] = ![a, b, c, d] := by
    funext r
    fin_cases r <;> rfl
  have hp : Fin.append a.outer b.point =
      ![h⁻¹ • u.val, -(h⁻¹ • u.val), s • v.val, -(s • v.val)] := by
    dsimp only [a]
    rw [diameter_outer]
    exact ha _ _ _ _
  have hl : Fin.append a.label b.label = ![i, i, j, j] := ha i i j j
  have hd : Function.Injective ![h⁻¹ • u.val, -(h⁻¹ • u.val), s • v.val, -(s • v.val)] :=
    hp ▸ a.joint_distinct b
  have hdil := dilate_spin hc ![i, i, j, j] hd 0 (div_pos hh hz)
  have h₁ : h / z * h⁻¹ = z⁻¹ := by field_simp
  have h₂ : h / z * s = z := by field_simp; linarith only [he]
  have hu : (fun r => (h / z) • (1 : Tensor).mulVec
      (![h⁻¹ • u.val, -(h⁻¹ • u.val), s • v.val, -(s • v.val)] r) + 0) =
      ![z⁻¹ • u.val, -(z⁻¹ • u.val), z • v.val, -(z • v.val)] := by
    funext r
    fin_cases r <;> simp [smul_neg, smul_smul, h₁, h₂]
  rw [hu, scale_width hh hs hz he, spin, magneticExtension_spin] at hdil
  rw [pairing, diameter_scale, ← mul_assoc]
  erw [hp, hl, spin, magneticExtension_spin]
  exact hdil.symm

def radialFamily (hh : 0 < h) (h1 : h < 1) (u : ι → Direction) (i : ι × Fin 2) :=
  diameter hh h1 (u i.1) i.2

def radialWeight (Δ h : ℝ) (c : ι → ℝ) (i : ι × Fin 2) : ℝ :=
  c i.1 * h ^ (2 * Δ)

theorem shell_cross
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) (hs : 0 < s) (s1 : s < 1) (hz : 0 < z)
    (he : z ^ 2 = h * s) (u : ι → Direction) (c : ι → ℝ) :
    Insertion.Radial.product (magneticExtension K) Δ (radialFamily hh h1 u) (radialWeight Δ h c)
      (radialFamily hs s1 u) (radialWeight Δ s c) = shellNorm K u c z := by
  simp only [Insertion.Radial.product, Fintype.sum_prod_type, shellNorm, shellPair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [← paired_two_widths hc hh h1 hs s1 hz he (u i) (u j) p q]
  simp only [radialWeight, radialFamily]
  ring

theorem shell_norm_nonneg
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (u : ι → Direction) (c : ι → ℝ) (h : ℝ) (hh : 0 < h) (h1 : h < 1) :
    0 ≤ shellNorm K u c h / h ^ 6 := by
  rw [← shell_cross hc hh h1 hh h1 hh (pow_two h)]
  exact div_nonneg (Insertion.Radial.pairing_nonneg hc _ _) (by positivity)

theorem shell_convex
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (u : ι → Direction) (c : ι → ℝ) :
    GeometricConvex (fun h => shellNorm K u c h / h ^ 6) := by
  intro h hh h1 s hs s1 z hz he
  have hp := Shear.product_sq_le hc (radialFamily hh h1 u) (radialWeight Δ h c)
    (radialFamily hs s1 u) (radialWeight Δ s c)
  rw [shell_cross hc hh h1 hs s1 hz he, shell_cross hc hh h1 hh h1 hh (pow_two h),
    shell_cross hc hs s1 hs s1 hs (pow_two s)] at hp
  dsimp only
  rw [div_pow, ← pow_mul, mul_comm (6 : ℕ), pow_mul, he, mul_pow, div_mul_div_comm]
  exact div_le_div_of_nonneg_right hp (by positivity)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
