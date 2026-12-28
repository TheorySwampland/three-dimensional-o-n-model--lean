module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Cut
import Mathlib.Tactic

/-! Removing a logarithmic total field with the second radial moment and a fixed-precision exceptional probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Shape (Phi Phi_pos)
open PhaseDiagram (PeriodicConfig torusMean torusLaw continuous_torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor fieldFactor_pos)
open Angle (delta)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

omit [AddCommGroup T] in
theorem cut_le (ν : Measure (PeriodicConfig N T)) [IsFiniteMeasure ν] (m : ℝ) {d : ℝ}
    (hd : 0 < d) :
    (∫ σ, cut m d ‖torusMean σ‖ ∂ν) ≤ ν.real {σ | d ≤ |‖torusMean σ‖ - m|} := by
  have he : MeasurableSet {σ : PeriodicConfig N T | d ≤ |‖torusMean σ‖ - m|} :=
    measurableSet_le measurable_const (((continuous_torusMean _ _).norm.sub continuous_const).abs
      |>.measurable)
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator he]
  refine integral_mono (((continuous_cut m d).comp (continuous_torusMean _ _).norm)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_const _).indicator he) fun σ => ?_
  rw [Set.indicator]
  split_ifs with h
  · exact (cut_range m d _).2
  · exact (cut_zero hd (le_of_not_ge h)).le

variable (N : ℕ+) (β : ℝ) (p : Site →+ T) {H L V d m : ℝ}

theorem down_mass (hH : 0 ≤ H) (hL : H ≤ √L * (m/2)) (hl : 0 < L)
    (hv : 0 ≤ V) (hv' : 2*V ≤ √L) (hs : spread N β p H ≤ (V/L)^2)
    (hm : m/2 ≤ radius N β p H) :
    1/2 ≤ normal N β p H 0 (radius N β p H) := by
  let a := center N β p H
  let x := radius N β p H
  let μ := law N β p H
  have hi : Integrable (fun σ => |square σ - a|) μ :=
    ((continuous_square N T).sub continuous_const).abs
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)

  have hj : Integrable (fun σ => Angle.weight N H 0 x ‖torusMean σ‖) μ :=
    ((continuous_weight _ _ _ x).comp (continuous_torusMean N T).norm)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu0 : Integrable (fun σ => 1 - √L * |square σ - a|) μ :=
    (integrable_const (1 : ℝ)).sub (hi.const_mul √L)
  have h := integral_mono hu0 hj
    (fun σ => by
      have hu := down_lower N hH hL hm (norm_nonneg (torusMean σ))
      rw [radius_sq] at hu
      exact hu)
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul] at h
  rw [← integral_weight]
  refine le_trans ?_ h
  have hu : √L * (V/L) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hv' (Real.sqrt_nonneg L), Real.mul_self_sqrt hl.le]
  have hf := mul_le_mul_of_nonneg_left (first_le N β p H (div_nonneg hv hl.le) hs)
    (Real.sqrt_nonneg L)
  exact le_sub_comm.mpr ((hf.trans hu).trans (by norm_num))

theorem down_abs (hH : 0 ≤ H) (hL : H ≤ √L * (m/2)) (hl : 0 < L)
    (hv : 0 ≤ V) (hv' : 2*V ≤ √L) (hs : spread N β p H ≤ (V/L)^2)
    (hm : m/2 ≤ radius N β p H) (hd : 0 < d) (hd' : H * (3*d) ≤ Real.log L / 2)
    (hx : |radius N β p H - m| ≤ d) :
    (∫ σ, |square σ - center N β p H| ∂law N β p 0) ≤
      2 * (V + V^2) / L +
        (law N β p 0).real {σ | d ≤ |‖torusMean σ‖ - m|} := by

  let x := radius N β p H
  let a := center N β p H
  let f (y : ℝ) := |y^2 - a|
  let w := Angle.weight N H 0 x
  let μ := law N β p H
  let ν := law N β p 0
  have hc : Continuous fun σ : PeriodicConfig N T => ‖torusMean σ‖ := (continuous_torusMean N T).norm
  have hf : Continuous f := ((continuous_id'.pow 2).sub continuous_const).abs
  have hw : Continuous w := continuous_weight _ _ _ _
  have hi {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun σ => g ‖torusMean σ‖) μ :=
    (hg.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi1 := hi (g := fun y => f y * w y) (hf.mul hw)
  have hi2 := (hi (g := fun y => (y^2-a)^2)
    (((continuous_id'.pow 2).sub continuous_const).pow 2)).const_mul L
  have hi3 := hi (g := fun y => cut m d y * w y) ((continuous_cut m d).mul hw)
  have h := integral_mono hi1 (((hi hf).fun_add hi2).fun_add hi3) fun σ => by
    have hu := down_upper N hH hL hl hm (radius_mem N β p H)
      ⟨norm_nonneg (torusMean σ), Typical.mean_bound σ⟩ hd hd' hx
    rw [radius_sq] at hu
    exact hu
  rw [integral_add ((hi hf).fun_add hi2) hi3, integral_add (hi hf) hi2,
    integral_const_mul] at h

  dsimp only [μ, w] at h
  rw [transfer N β p H 0 x hf, transfer N β p H 0 x (continuous_cut m d)] at h
  have hm' := down_mass N β p hH hL hl hv hv' hs hm
  have hn : 0 < normal N β p H 0 x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hm'
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add]
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (cut_le ν m hd) hn.le))
  refine (add_le_add (first_le N β p H (div_nonneg hv hl.le) hs)
    (mul_le_mul_of_nonneg_left hs hl.le)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm' (by positivity))
  field_simp


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
