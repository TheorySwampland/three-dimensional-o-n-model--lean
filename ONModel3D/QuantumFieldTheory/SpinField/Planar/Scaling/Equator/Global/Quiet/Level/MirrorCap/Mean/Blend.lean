module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Pair

/-! Superpose cap readings with a bounded continuous density. Their
mixed and square norms are exactly the two-point form of the averaged
densities, which gives convergence in the field Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Sphere (weight_pos weight_integrable smooth_weight cap cap_mem capMass capMass_pos
  capMass_eq cap_comm localWeight)
open Sphere.Probe (Below product patch)
open Sphere.Probe (Reads reads_patch below_local integrable_patch product_limit)

variable {Q : FieldLaw 2} {Δ c s : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) {f p : P → ℝ} {X : Lp ℝ 2 Q.toMeasure}

def blend (f : P → ℝ) (s : ℝ) : Lp ℝ 2 Q.toMeasure :=
  (capMass s)⁻¹ • ∫ a, (Sphere.weight 3 a * f a) • patch hu s a

include hΔ

theorem Mask.blend_integrable (h : Mask f) (s : ℝ) :
    Integrable (fun a => (Sphere.weight 3 a * f a) • patch hu s a) := by
  refine (integrable_patch hu hΔ s).norm.mono'
    ((((smooth_weight 3).continuous.mul h.continuous).smul
      (Sphere.Probe.patch_continuous hu hΔ s)).aestronglyMeasurable) (.of_forall fun a => ?_)
  rw [norm_smul,norm_smul,norm_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) ?_) (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (h.range a).1]
  exact (h.range a).2

theorem Mask.inner_blend (h : Mask f) (s : ℝ) (X : Lp ℝ 2 Q.toMeasure) :
    ⟪X,blend hu f s⟫_ℝ =
      (∫ a, Sphere.weight 3 a * f a * ⟪X,patch hu s a⟫_ℝ) / capMass s := by
  rw [blend,real_inner_smul_right,← integral_inner (h.blend_integrable hu hΔ s),div_eq_inv_mul]
  simp only [real_inner_smul_right]

theorem Mask.mixed (h : Mask f) (s : ℝ) (hX : Reads hu p X) (hp : Below Δ p) :
    ⟪X,blend hu f s⟫_ℝ = ∫ x, product Δ p (Mean.layer Δ s f) x := by
  rw [h.inner_blend hu hΔ,← average_right h s hp hΔ]
  simp_rw [fun a => hX.gram (reads_patch hu hΔ s a) hΔ]

theorem Mask.square (h : Mask f) (hs : 0 < s) :
    ⟪blend hu f s,blend hu f s⟫_ℝ = ∫ x, product Δ (Mean.layer Δ s f) (Mean.layer Δ s f) x := by
  rw [h.inner_blend hu hΔ,← average_left h s (h.layer hs) hΔ]
  refine congrArg (· / capMass s) (integral_congr_ae (.of_forall fun a => ?_))
  dsimp only
  rw [real_inner_comm]
  exact congrArg _ (h.mixed hu hΔ s (reads_patch hu hΔ s a) (below_local _ _ _))

theorem Mask.blend_limit (h : Mask f) (hp : Below Δ p) (hX : Reads hu p X)
    (he : ∀ x, p x = Sphere.weight (3-Δ) x * f x)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hl : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => blend hu f (s n)) atTop (𝓝 X) := by
  have h₀ : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,.of_forall hs⟩
  have ht : ∀ᵐ x, Tendsto (fun n => Mean.layer Δ (s n) f x) atTop (𝓝 (p x)) := by
    refine .of_forall fun x => ?_
    rw [he]
    exact (h.layer_limit Δ x).comp h₀
  have hb (n) : Below Δ (Mean.layer Δ (s n) f) := h.layer (hs n)
  have h₁ := product_limit hΔ (fun _ => hp) hb (.of_forall fun _ => tendsto_const_nhds) ht
  have h₂ := product_limit hΔ hb hb ht ht
  have h₃ := ((tendsto_const_nhds (x := ⟪X,X⟫_ℝ)).sub (h₁.const_mul 2)).add h₂
  rw [hX.gram hX hΔ,show ∀ a : ℝ, a-2*a+a=0 from fun a => by ring] at h₃
  have hh : Tendsto (fun n => ‖X - blend hu f (s n)‖^2) atTop (𝓝 0) := by
    refine h₃.congr fun n => ?_
    rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      hX.gram hX hΔ,h.mixed hu hΔ _ hX hp,h.square hu hΔ (hs n)]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _),norm_sub_rev (blend hu f _)] using hh.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Mean
