module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Scaling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio

/-! Zooming by a fixed factor along an infrared row retains the same
limiting law whenever that particular law is scale invariant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Critical.Interaction Filter MeasureTheory
open scoped Topology

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {r t Δ : ℝ}

theorem spatial_spatial (hr : 0 < r) (ht : 0 < t) (f : SpinTest 2) :
    spatial r (spatial t f) = spatial (t*r) f := by
  have ha {u : ℝ} (hu : 0 < u) (g : SpinTest 2) (x : QFTInfra.Foundation.Point 2) :
      spatial u g x = (u^3)⁻¹ • g (u⁻¹ • x) := by
    rw [spatial, dite_eq_left hu]
    rfl
  apply SchwartzMap.ext
  intro x
  rw [ha hr, ha ht, ha (mul_pos ht hr), smul_smul, smul_smul, mul_pow, mul_inv, mul_inv,
    mul_comm ((r^3)⁻¹)]

theorem zoom_map (P : FieldLaw 2) (G : ℝ → ℝ) (r : ℝ) :
    zoom P G r = P.map (fun ω => (Real.sqrt (G r))⁻¹ • ω.comp (spatial r)) := by
  have hc : Continuous (fun ω : Field 2 => ω.comp (spatial r)) :=
    ((spatial r).precomp ℝ).continuous
  apply ProbabilityMeasure.toMeasure_injective
  simp only [zoom, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hc.measurable]
  rfl

/-- Exact composition of the two measured spatial and magnetic units. -/
theorem zoom_zoom (P : FieldLaw 2) (hr : 0 < r) (ht : 0 < t) (hG : 0 < G r) :
    zoom (zoom P G r) (fun s => G (s*r) / G r) t = zoom P G (t*r) := by
  have hc (s c : ℝ) : Continuous (fun ω : Field 2 => c • ω.comp (spatial s)) :=
    (continuous_const_smul c).comp ((spatial s).precomp ℝ).continuous
  apply ProbabilityMeasure.toMeasure_injective
  simp only [zoom_map, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (hc _ _).measurable (hc _ _).measurable]
  refine congrArg (fun f => P.toMeasure.map f) ?_
  funext ω
  apply ContinuousLinearMap.ext
  intro f
  simp only [Function.comp_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    spatial_spatial hr ht, Real.sqrt_div' _ hG.le, inv_div, ← mul_assoc]
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ (Real.sqrt_pos.mpr hG).ne', one_div]

theorem zoom_fixed (hQ : Scales Q Δ) (ht : 0 < t) :
    zoom Q (fun x => x^(-2*Δ)) t = Q := by
  let u : Spacing := ⟨t⁻¹, inv_pos.mpr ht⟩
  have hs : Q.map (fun ω => ω.comp (Dilation.pull u)) =
      Q.map (fun ω => u.val^(Δ-3) • ω) := hQ u
  have hsp : Q.map (fun ω => ω.comp (spatial t)) =
      (Q.map (fun ω => ω.comp (Dilation.pull u))).map (fun ω => (t^3)⁻¹ • ω) := by
    have hc : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull u)) :=
      ((Dilation.pull u).precomp ℝ).continuous
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_const_smul _).measurable hc.measurable]
    refine congrArg (fun f => Q.toMeasure.map f) ?_
    funext ω
    apply ContinuousLinearMap.ext
    intro f
    rw [spatial, dite_eq_left ht, ContinuousLinearMap.comp_apply,
      smul_apply, map_smul]
    rfl
  have he : (Real.sqrt (t^(-2*Δ)))⁻¹ * ((t^3)⁻¹ * u.val^(Δ-3)) = 1 := by
    change (Real.sqrt (t^(-2*Δ)))⁻¹ * ((t^3)⁻¹ * (t⁻¹)^(Δ-3)) = 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_natCast t 3, ← Real.rpow_neg ht.le, ← Real.rpow_neg_eq_inv_rpow,
      ← Real.rpow_add ht, ← Real.rpow_add ht]
    push_cast
    convert Real.rpow_zero t using 2
    ring
  rw [zoom, hsp, hs, map_smul_map_smul, map_smul_map_smul, mul_assoc, he]
  simp only [one_smul]
  exact ProbabilityMeasure.toMeasure_injective Measure.map_id

theorem zoom_limit_fixed {S : ℕ → ℝ} (hG : ∀ s, 0 < s → 0 < G s)
    (hS : Tendsto S atTop atTop) (hv : Tendsto (zoom P G ∘ S) atTop (𝓝 Q))
    (hQ : Scales Q Δ) (ht : 0 < t)
    (hg : Tendsto (fun i => G (t * S i) / G (S i)) atTop (𝓝 (t^(-2*Δ)))) :
    Tendsto (fun i => zoom P G (t * S i)) atTop (𝓝 Q) := by
  have hc : Continuous (fun ω : Field 2 => ω.comp (spatial t)) :=
    ((spatial t).precomp ℝ).continuous
  have hf := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hv hc
  have hm := hg.sqrt.inv₀ (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'
  have hl := tendsto_map_smul hf hm
  have hfix := zoom_fixed hQ ht
  unfold zoom at hfix
  rw [hfix] at hl
  refine hl.congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0] with i hi
  exact zoom_zoom P hi ht (hG _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
