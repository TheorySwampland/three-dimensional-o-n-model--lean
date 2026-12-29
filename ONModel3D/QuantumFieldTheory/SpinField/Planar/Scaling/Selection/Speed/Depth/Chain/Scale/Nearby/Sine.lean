module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.Normed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fourth moment in the lattice unit controls the single-probe
sine error after normalization of the field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical MeasureTheory Reference
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)

private theorem abs_sine_error (x : ℝ) : |Real.sin x - x| ≤ 2 * x ^ 2 := by
  by_cases hx : |x| ≤ 1
  · have h : |x| ^ 3 ≤ x ^ 2 := calc
      _ = |x| ^ 2 * |x| := pow_succ _ 2
      _ ≤ |x| ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = x ^ 2 := by rw [mul_one, sq_abs]
    rw [abs_sub_comm]
    exact (Real.abs_sub_sin_le x).trans (by linarith only [h, sq_nonneg x])
  · have h : |x| ≤ x ^ 2 := by
      simpa only [one_mul, ← pow_two, sq_abs] using
        mul_le_mul_of_nonneg_right (le_of_not_ge hx) (abs_nonneg x)
    exact (abs_sub _ _).trans (by linarith only [Real.abs_sin_le_one x, le_of_not_ge hx, h])

private theorem sine_error {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) :
    |Reference.Observation.sine ξ x - x| ≤ 2 * ξ * x ^ 2 := by
  rw [Reference.Observation.sine_eq hξ.ne', div_sub' hξ.ne', abs_div, abs_of_pos hξ]
  apply (div_le_iff₀ hξ).mpr
  convert abs_sine_error (ξ * x) using 1
  ring

theorem sine {Q : FieldLaw 2} {Δ freq M : ℝ} {c : Spacing} {ψ : RealTest}
    (s : Letter.Packet.Field.Radial.System Q Δ)
    (hfour : (∫ ω, (ω (componentTest 0 ψ))^4 ∂(Q.map (fun ω => c.val • ω)).toMeasure) ≤ M)
    (hfreq : 0 < freq) (i : Site) :
    let L := c.val / gain Q
    let u := Low.probes ψ (fun _ : Fin 1 => 0) (fun _ => i)
    lpNorm (Reference.Observation.word (freq * L) u - Reference.Observation.word 0 u)
      2 (normalizedLaw Q).toMeasure
      ≤ 2 * freq * Real.sqrt M / L := by
  intro L u
  have hL : 0 < L := div_pos c.property s.positive
  have hξ := mul_pos hfreq hL
  let x := Reference.translate i (componentTest 0 ψ)
  let V (ω : Field 2) := (ω x) ^ 4
  let f (ω : Field 2) := (ω (componentTest 0 ψ)) ^ 4
  let μ := (Q.map (fun ω => c.val • ω)).toMeasure
  have hV : Measurable V := (continuous_eval_const x).measurable.pow_const 4
  have hf : Measurable f := (continuous_eval_const (componentTest 0 ψ)).measurable.pow_const 4
  have hnormed := Letter.Packet.Field.Radial.normed_integral (Q := Q) c s.positive hV
  change (∫ ω, V (L • ω) ∂(normalizedLaw Q).toMeasure) = ∫ ω, V ω ∂μ at hnormed
  simp only [V, smul_apply, smul_eq_mul, mul_pow] at hnormed
  have hshift := Meet.Restart.preserving (Recovery.Layer.Match.Sphere.conformal_map s.covariance c.val) i
  have htrans : (∫ ω, V ω ∂μ) = ∫ ω, f ω ∂μ := by
    change (∫ ω, f (Meet.Restart.shift i ω) ∂μ) = _
    exact (integral_map hshift.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
      (by rw [hshift.map_eq])
  have hmoment : (∫ ω, V ω ∂(normalizedLaw Q).toMeasure) ≤ M / L ^ 4 := by
    apply (le_div_iff₀ (pow_pos hL 4)).mpr
    rw [mul_comm, ← integral_const_mul]
    exact (hnormed.trans htrans).le.trans hfour
  have hM : 0 ≤ M := (integral_nonneg fun _ => by positivity).trans hfour
  have hVi : Integrable V (normalizedLaw Q).toMeasure := by
    simpa only [V, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      s.regular.products 4 (fun _ : Fin 4 => x)
  have hu : u = [x] := by
    simp only [u, x, Low.probes, List.ofFn_succ, List.ofFn_zero]
    rfl
  let F := Reference.Observation.word (freq * L) u - Reference.Observation.word 0 u
  have hF : Continuous F :=
    (Reference.Observation.continuous_word _ _).sub (Reference.Observation.continuous_word _ _)
  have hpoint (ω : Field 2) : F ω ^ 2 ≤ (2 * (freq * L)) ^ 2 * V ω := by
    have h : |F ω| ≤ 2 * (freq * L) * (ω x) ^ 2 := by
      simpa [F, hu, Reference.Observation.word, Reference.Observation.sine] using sine_error hξ (ω x)
    rw [← sq_abs (F ω)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by unfold V; ring)
  rw [Low.norm_square hF.aestronglyMeasurable]
  calc
    _ ≤ Real.sqrt ((2 * (freq * L)) ^ 2 * (M / L ^ 4)) := by
      apply Real.sqrt_le_sqrt
      refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        (hVi.const_mul _) (.of_forall hpoint)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmoment (sq_nonneg _)
    _ = 2 * freq * Real.sqrt M / L := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div hM,
        show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg L)]
      field_simp [hL.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end
