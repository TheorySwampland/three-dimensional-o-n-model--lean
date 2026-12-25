module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import UniqueCFT.Analysis.Multiplicative
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.AtTopBotIxx

/-! The cell volume enters the scale ratio with a third power. A fixed
dilated probe reads that ratio from the second moments of the same laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2}

namespace Dilation

def mesh (r a : Spacing) : Spacing := ⟨r.val * a.val, mul_pos r.property a.property⟩

theorem tendsto_mesh (r : Spacing) : Tendsto (mesh r) atBot atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [eventually_le_atBot (⟨b.val / r.val, div_pos b.property r.property⟩ : Spacing)]
    with a ha
  exact (le_div_iff₀' r.property).mp ha

def space (r : Spacing) : Point 2 ≃L[ℝ] Point 2 :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r.val r.property.ne')

def pull (r : Spacing) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (space r)

def probe (r : Spacing) (p : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (space r) p

theorem probe_ne_zero (r : Spacing) (hp : p ≠ 0) : probe r p ≠ 0 := by
  intro h
  apply hp
  apply SchwartzMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (space r).surjective x
  exact congrArg (fun f : RealTest => f y) h

/-- Exact change of lattice spacing in the raw Riemann sum. -/
theorem raw (hS : IsRawField S) (r a : Spacing) (σ : SpinConfiguration 2) (f : SpinTest 2) :
    S (mesh r a) σ f = r.val ^ 3 * S a σ (pull r f) := by
  apply ((hS (mesh r a)).2 σ f).unique
  apply (((hS a).2 σ (pull r f)).mul_left (r.val ^ 3)).congr_fun
  intro x
  have he : space r (fun i => a.val * (x i : ℝ)) =
      (fun i => (mesh r a).val * (x i : ℝ)) := by
    funext i
    exact (mul_assoc r.val a.val (x i : ℝ)).symm
  change (r.val * a.val) ^ 3 * 1 * ⟪f (fun i => (mesh r a).val * (x i : ℝ)), (σ x).val⟫_ℝ =
    r.val ^ 3 * (a.val ^ 3 * 1 * ⟪f (space r (fun i => a.val * (x i : ℝ))), (σ x).val⟫_ℝ)
  rw [he, mul_pow, mul_one, mul_one, mul_assoc]

theorem norm (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (r a : Spacing) (p : RealTest) :
    probeNorm ν S p (mesh r a) = r.val ^ 3 * probeNorm ν S (probe r p) a := by
  have he : pull r (componentTest 0 p) = componentTest 0 (probe r p) := by
    apply SchwartzMap.ext
    intro x
    rfl
  unfold probeNorm
  simp only [raw hS, he, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg r.property.le 3)]

/-- A continuous positive-mesh function with strictly positive scale
limits has a single power exponent on all positive dilations. -/
theorem power {b : Spacing → ℝ} (hc : Continuous b)
    (h : ∀ r : Spacing, ∃ q : ℝ, 0 < q ∧
      Tendsto (fun a => b (mesh r a) / b a) atBot (𝓝 q)) :
    ∃ Δ : ℝ, ∀ r : Spacing, Tendsto (fun a => b (mesh r a) / b a) atBot (𝓝 (r.val ^ Δ)) := by
  let Z := fun a : ℝ => if ha : 0 < a then b ⟨a, ha⟩ else 0
  have hm (a : ℝ) (ha : 0 < a) : Measurable (fun t : ℝ => Z (Real.exp t * a)) := by
    have hu : Continuous (fun t : ℝ =>
        (⟨Real.exp t * a, mul_pos (Real.exp_pos t) ha⟩ : Spacing)) :=
      (Real.continuous_exp.mul continuous_const).subtype_mk _
    simpa only [Z, dite_eq_left (mul_pos (Real.exp_pos _) ha), Function.comp_def] using
      (hc.comp hu).measurable
  have ht (r : Spacing) (q : ℝ) : Tendsto (fun a : ℝ => Z (r.val * a) / Z a) (𝓝[>] 0) (𝓝 q) ↔
      Tendsto (fun a => b (mesh r a) / b a) atBot (𝓝 q) := by
    rw [← tendsto_comp_coe_Ioi_atBot]
    simp only [Z, dite_eq_left (mul_pos r.property (Set.mem_Ioi.mp (Subtype.property _))),
      dite_eq_left (Set.mem_Ioi.mp (Subtype.property _)), mesh]
  obtain ⟨Δ, hΔ⟩ := UniqueCFT.exists_rpow_of_positive_scale_ratios Z hm (by
    intro r hr
    obtain ⟨q, hq, hl⟩ := h ⟨r, hr⟩
    exact ⟨q, hq, (ht ⟨r, hr⟩ q).mpr hl⟩)
  exact ⟨Δ, fun r => (ht r _).mp (hΔ r.val r.property)⟩

private theorem map_pull (hS : IsRawField S) (r a : Spacing)
    (ha : 0 < probeNorm ν S p a) (hr : 0 < probeNorm ν S p (mesh r a)) :
    (law ν S (probeUnit ν S p) a).map (fun ω => ω.comp (pull r)) =
      (law ν S (probeUnit ν S p) (mesh r a)).map
        (fun ω => (probeNorm ν S p (mesh r a) / probeNorm ν S p a / r.val ^ 3) • ω) := by
  have hm (b : Spacing) : Measurable (fun σ => (probeUnit ν S p b).val • S b σ) :=
    ((lattice_scaled hS (probeUnit ν S p)) b).1
  have hh : Continuous (fun ω : Field 2 => ω.comp (pull r)) := ((pull r).precomp ℝ).continuous
  apply ProbabilityMeasure.toMeasure_injective
  simp only [law, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hh.measurable (hm a),
    Measure.map_map (continuous_const_smul _).measurable (hm (mesh r a))]
  refine congrArg (fun f => ν.toMeasure.map f) ?_
  funext σ
  apply ContinuousLinearMap.ext
  intro f
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    raw hS, probeUnit, dite_eq_left ha, dite_eq_left hr]
  have h : 0 < r.val := r.property
  field_simp

/-- At a fixed dilation, both meshes converge to the same law. The
pullback removes the power of three contributed by the cell volume. -/
theorem scales {Δ : ℝ} (hS : IsRawField S) (hb : ∀ᶠ a in atBot, 0 < probeNorm ν S p a)
    (hl : Tendsto (law ν S (probeUnit ν S p)) atBot (𝓝 μ))
    (hΔ : ∀ r : Spacing, Tendsto (fun a => probeNorm ν S p (mesh r a) / probeNorm ν S p a)
      atBot (𝓝 (r.val ^ Δ))) : Scales μ Δ := by
  have := OrderedPhase.fieldLaw_t2Space 2
  intro r
  change μ.map (fun ω => ω.comp (pull r)) = μ.map (fun ω => r.val ^ (Δ - 3) • ω)
  have ht : Tendsto (fun a => probeNorm ν S p (mesh r a) / probeNorm ν S p a / r.val ^ 3)
      atBot (𝓝 (r.val ^ (Δ - 3))) := by
    rw [Real.rpow_sub r.property, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
    exact (hΔ r).div_const _
  obtain ⟨a, ha⟩ := (atBot : Filter Spacing).exists_seq_tendsto
  have hr := (tendsto_mesh r).comp ha
  have hh : Continuous (fun ω : Field 2 => ω.comp (pull r)) := ((pull r).precomp ℝ).continuous
  refine tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hl.comp ha) hh)
    (tendsto_map_smul (hl.comp hr) (ht.comp ha)) ?_
  filter_upwards [ha.eventually hb, hr.eventually hb] with j hj hj'
  exact map_pull hS r (a j) hj hj'

/-- Every dilation of the chosen nonzero probe has positive variance in
the limit, so none of the scale ratios can collapse to zero. -/
theorem ratio (hS : IsRawField S) (hp : p ≠ 0) (hb : ∀ᶠ a in atBot, 0 < probeNorm ν S p a)
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ) (hn : IsNondegenerate μ)
    (r : Spacing) :
    ∃ q : ℝ, 0 < q ∧
      Tendsto (fun a => probeNorm ν S p (mesh r a) / probeNorm ν S p a) atBot (𝓝 q) := by
  have hq := Real.sqrt_pos.mpr (hn.2 0 (probe r p) (probe_ne_zero r hp))
  have ht := (hl.2 2 (fun _ => componentTest 0 (probe r p))).2.2
  simp only [mixedMoment, Fin.prod_const] at ht
  refine ⟨_, mul_pos (pow_pos r.property 3) hq, (ht.sqrt.const_mul (r.val ^ 3)).congr' ?_⟩
  filter_upwards [hb] with a ha
  have hnn : 0 ≤ probeNorm ν S (probe r p) a := Real.sqrt_nonneg _
  rw [second_law ν hS, Real.sqrt_sq (mul_nonneg (probeUnit ν S p a).property.le hnn), norm ν hS]
  simp only [probeUnit, dite_eq_left ha, div_eq_mul_inv, mul_assoc]
  rw [mul_comm (probeNorm ν S p a)⁻¹]

end Dilation

/-- Full convergence fixes the relative units at all dilations. The
corresponding law on the strong dual acts on the entire vector test. -/
theorem scales_of_probe_limit (hS : IsRawField S) (hp : p ≠ 0)
    (hb : ∀ᶠ a in atBot, 0 < probeNorm ν S p a) (hc : Continuous (probeNorm ν S p))
    (hl : HasFieldLimit atBot (law ν S (probeUnit ν S p)) μ) (hn : IsNondegenerate μ) :
    ∃ Δ : ℝ, Scales μ Δ ∧ ∀ r : Spacing, Tendsto (fun a : Spacing =>
      probeNorm ν S p ⟨r.val * a.val, mul_pos r.property a.property⟩ / probeNorm ν S p a)
      atBot (𝓝 (r.val ^ Δ)) := by
  obtain ⟨Δ, hΔ⟩ := Dilation.power hc (Dilation.ratio hS hp hb hl hn)
  exact ⟨Δ, Dilation.scales hS hb hl.1 hΔ, hΔ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
end
