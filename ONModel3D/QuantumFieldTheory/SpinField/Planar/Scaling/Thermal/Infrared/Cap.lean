module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Point

/-! Uniform first absolute moment on the fourfold free cube. The
centered term uses the same whole-lattice second moments as the free
term after adding bonds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

namespace Row

variable {R : Row} {H : Dipole} {r s : ℝ} {G : ℝ → ℝ}

theorem inner_sample_zero (R : Row) (hH : H.Inside) (hr : 1 ≤ r) (hs : r ≤ s)
    (x : Site) (hx : x ∉ box (4 * R.radius s)) :
    (H.scale r).1 (latticePoint (reciprocal R.n R.pos).val x) = 0 ∧
    (H.scale r).2 (latticePoint (reciprocal R.n R.pos).val x) = 0 := by
  have hr₀ := zero_lt_one.trans_le hr
  have hN : (1:ℝ) ≤ R.radius s := by exact_mod_cast (show 1 ≤ R.radius s from R.radius_pos (hr.trans hs))
  have hn := R.pos
  have hf : (R.n : ℝ)*s < R.radius s + (1:ℝ) := Nat.lt_floor_add_one _
  have hbig : 1/16 < ‖r⁻¹ • latticePoint (reciprocal R.n R.pos).val x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
      Decay.Flat.norm_latticePoint (reciprocal R.n R.pos).property.le, dist_zero_right,
      lt_inv_mul_iff₀ hr₀]
    change r * (1/16) < (R.n:ℝ)⁻¹ * ‖x‖
    rw [lt_inv_mul_iff₀ (Nat.cast_pos.mpr hn)]
    have hu := lt_of_not_ge (mt mem_box_norm.mpr hx)
    push_cast at hu
    linarith only [hu, hN, hf, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg R.n : (0:ℝ) ≤ R.n)]
  obtain ⟨ha, hb⟩ := hH _ hbig
  simp only [Dipole.scale, resize_apply _ hr₀, ha, hb, mul_zero, and_self]

theorem center_bound (hβ : 0 ≤ R.β) (hH : H.Admissible) (hi : H.Inside)
    (hr : 1 ≤ r) (hs : r ≤ s) :
    (∫ σ, |center R.state (sample R.raw R.z (reciprocal R.n R.pos) (H.scale r)) σ|
      ∂(R.cube s).toMeasure) ≤
      2 * (second R.field (resize H.1 r) + second R.field (resize H.2 r)) := by
  have hw := hH.scale (zero_lt_one.trans_le hr)
  have he := R.inner_sample_zero hi hr hs
  have ha := free_moment_le hβ R.raw R.z _ hw.1 hw.1
    (fun x hx => ⟨(he x hx).1, (he x hx).1⟩)
  have hb := free_moment_le hβ R.raw R.z _ hw.2 hw.2
    (fun x hx => ⟨(he x hx).2, (he x hx).2⟩)
  rw [two_mul]
  refine (center_abs_le _ _ _).trans (add_le_add
    ((sample_abs_le _ _ _ _ _).trans (add_le_add ha hb)) (sample_abs_le _ _ _ _ _))

theorem probe_bound (hβ : 0 ≤ R.β) (hH : H.Admissible) (hi : H.Inside)
    (hr : 1 ≤ r) (hs : r ≤ s) (hG : 0 < G r) {D : ℝ}
    (hu : ∀ γ : Cubic, second R.field (resize (H.rotate γ).1 r) +
      second R.field (resize (H.rotate γ).2 r) ≤ D * G r) :
    (∫ σ, |R.probe G H r σ| ∂(R.cube s).toMeasure) ≤ 2 * D := by
  let X (γ : Cubic) := center R.state
    (sample R.raw R.z (reciprocal R.n R.pos) ((H.rotate γ).scale r))
  have hi' (γ : Cubic) : Integrable (fun σ => |X γ σ|) (R.cube s).toMeasure :=
    (X γ).continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpos : 0 < 48 * G r := by positivity
  have ht (σ : SpinConfiguration 2) : |R.probe G H r σ| ≤ (48 * G r)⁻¹ * ∑ γ, |X γ σ| := by
    simp only [probe, inner, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul,
      abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (inv_pos.mpr hpos).le
  refine (integral_mono ((R.probe G H r).continuous.abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((integrable_finsetSum _ (fun γ _ => hi' γ)).const_mul _) ht).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun γ _ => hi' γ), inv_mul_le_iff₀ hpos]
  refine (Finset.sum_le_sum fun γ _ =>
    (center_bound hβ (hH.rotate γ) (hi.rotate γ) hr hs).trans
      (mul_le_mul_of_nonneg_left (hu γ) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_cubic, nsmul_eq_mul]
  push_cast
  ring

end Row

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
