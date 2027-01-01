module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Divide a test by the regularized damping factor. The remainder has vanishing weighted norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

variable {z : Point 2} {C t : ℝ} {f g : Point 2 → ℝ} {L : Reading}

def quotient (z : Point 2) (f : Point 2 → ℝ) (t : ℝ) (x : Point 2) :=
  f x / (damp z x + t)

theorem quotient_test (hf : SmoothTest f) (ht : 0 < t) (z : Point 2) :
    SmoothTest (quotient z f t) := by
  obtain ⟨B,hB⟩ := hf.2
  have hp (q) := add_pos_of_nonneg_of_pos (damp_nonneg z q) ht
  refine ⟨hf.1.div ((damp_smooth z).add contDiff_const) (fun q => (hp q).ne'),
    B/t, fun q => ?_⟩
  rw [quotient,abs_div,abs_of_pos (hp q)]
  exact div_le_div₀ ((abs_nonneg _).trans (hB q)) (hB q) ht
    (le_add_of_nonneg_left (damp_nonneg _ _))

theorem Vanishes.sub (hf : Vanishes z f) (hg : Vanishes z g) : Vanishes z (f-g) :=
  ⟨hf.1.sub hg.1,by rw [Pi.sub_apply,hf.2.1,hg.2.1,sub_zero],
    by rw [Pi.sub_apply,hf.2.2,hg.2.2,sub_zero]⟩

theorem Control.sub (h : Control z C L) (hf : SmoothTest f) (hg : SmoothTest g) :
    L (f-g) = L f - L g := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ g,h.add hf (hg.mul _),h.smul hg,neg_one_mul,sub_eq_add_neg]

theorem discard (hf : Vanishes z f) (hC : 0 ≤ C) :
    Tendsto (fun t => ∫ q, |(f - damp z * quotient z f t) q| * price C z q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  conv_rhs => rw [← integral_zero (Point 2) ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (lower_cost hf C) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using
      (lower_cost (hf.sub (damped z (quotient_test hf.1 ht z))) C).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    filter_upwards with q
    have hp := add_pos_of_nonneg_of_pos (damp_nonneg z q) ht'
    have he : (f - damp z * quotient z f t) q = f q * (t / (damp z q + t)) := by
      rw [Pi.sub_apply,Pi.mul_apply,quotient]
      field_simp
      ring
    have hn := Diagonal.price_nonneg hC z q
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hn),he,abs_mul,
      abs_of_pos (div_pos ht' hp)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one hp).mpr (le_add_of_nonneg_left (damp_nonneg _ _)))) hn
  filter_upwards [volume.ae_ne 0,volume.ae_ne z] with q ha hb
  have ht : Tendsto (fun t : ℝ => damp z q + t) (𝓝[>] 0) (𝓝 (damp z q + 0)) :=
    tendsto_const_nhds.add nhdsWithin_le_nhds
  have hp := damp_positive ha hb
  rw [add_zero] at ht
  have he := ((tendsto_const_nhds (x := f q)).sub
    (((tendsto_const_nhds (x := f q)).div ht hp.ne').const_mul (damp z q)))
  rw [mul_div_cancel₀ _ hp.ne',sub_self] at he
  simpa only [abs_zero,zero_mul,quotient,Pi.sub_apply,Pi.mul_apply] using! he.abs.mul_const (price C z q)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
