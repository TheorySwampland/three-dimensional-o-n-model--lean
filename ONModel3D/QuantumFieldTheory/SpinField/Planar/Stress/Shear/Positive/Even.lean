module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Doublet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Difference
import Mathlib.Tactic.Module

/-! At fixed separation of the two unscaled points, changing their
common center gives no third-order even coefficient. The exterior
translation contributes two powers of h, and the connected diameter
is little-o of h. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open scoped ContDiff

variable {n : ℕ} {y : Config 2 n} {l : Fin n → Fin 2} {a p q : Point 2} {r : ℝ}

def bend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (h : ℝ) :=
  f h + f (-h) - (2 : ℝ) • f 0

theorem bend_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (u : Direction) (hr : 0 < r) {f : ℝ → Magnetic K Δ} (hf : ContDiffAt ℝ ∞ f 0) :
    Tendsto (fun t => ⟪centered K Δ (t * r) u, bend f t⟫ / t ^ 3) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := even_difference hf
  have hs : Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝[>] 0) :=
    (UniqueCFT.tendsto_pos_mul_zero hr).congr fun _ => mul_comm _ _
  have hlim := ((centered_small hν hS h u).comp hs).mul_const (r * C)
  rw [zero_mul] at hlim
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hC] with t ht hb
  change 0 < t at ht
  rw [Function.comp_apply, Function.comp_apply, abs_div, abs_of_pos (pow_pos ht _)]
  refine (div_le_div_of_nonneg_right
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
      (pow_pos ht 3).le).trans_eq ?_
  field_simp

theorem doublet_center (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (u : Direction) (hh : 0 < h) (hr : 0 < r) (h1 : h * r < 1) :
    doublet K Δ l y (r • u.val) (-(r • u.val)) h =
      (r ^ (2 * Δ))⁻¹ * ⟪shellState (magneticExtension K) Δ (h * r) u.val, outside K Δ l y⟫ := by
  have he : translate y 0 h = y := by funext i; simp [translate]
  have hg := doublet_shift (u := u) hc l hy (a := 0) (by rw [he]; exact ho) hh hr h1
    (sub_zero (r • u.val)) (sub_zero (-(r • u.val)))
  rwa [he] at hg

theorem symmetric_difference (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    (hh : 0 < h) (hr : 0 < r) (h1 : h * r < 1) {u : Direction}
    (hp : p - a = r • u.val) (hq : q - a = -(r • u.val))
    (ho₁ : ∀ i, 1 < radius (translate y a h i))
    (ho₂ : ∀ i, 1 < radius (translate y a (-h) i)) :
    doublet K Δ l y p q h + doublet K Δ l y (-q) (-p) h -
      2 * doublet K Δ l y (r • u.val) (-(r • u.val)) h =
      (r ^ (2 * Δ))⁻¹ * ⟪centered K Δ (h * r) u,
        bend (fun t => outside K Δ l (translate y a t)) h⟫ := by
  have hp' : -q - -a = r • u.val := by
    rw [show -q - -a = -(q - a) by abel, hq, neg_neg]
  have hq' : -p - -a = -(r • u.val) := by rw [← hp]; abel
  have he : translate y (-a) h = translate y a (-h) := by funext i; simp [translate]
  have hv := doublet_shift hc l hy (a := -a) (by rw [he]; exact ho₂) hh hr h1 hp' hq'
  rw [he] at hv
  rw [doublet_shift hc l hy ho₁ hh hr h1 hp hq, hv, doublet_center hc l hy ho u hh hr h1,
    centered, bend, translate_zero, inner_sub_left, real_inner_smul_left]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    vacuum_translate hc l hy ho a ho₁, vacuum_translate hc l hy ho a ho₂]
  ring

theorem even_center (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (l : Fin n → Fin 2) (hy : Function.Injective y) (ho : ∀ i, 1 < radius (y i))
    {p q : Point 2} (hne : p ≠ q) :
    Tendsto (fun t => (doublet K Δ l y p q t + doublet K Δ l y (-q) (-p) t -
      2 * doublet K Δ l y (half p q) (-(half p q)) t) / t ^ 3) (𝓝[>] 0) (𝓝 0) := by
  let a := (1 / 2 : ℝ) • (p + q)
  let r := radius (half p q)
  have hr : 0 < r := radius_pos (half_ne hne)
  let u : Direction := ⟨r⁻¹ • half p q, by
    rw [radius_smul (inv_pos.mpr hr).le]
    exact inv_mul_cancel₀ hr.ne'⟩
  have hu : r • u.val = half p q := smul_inv_smul₀ hr.ne' _
  have hp : p - a = r • u.val := by rw [hu]; unfold a half; module
  have hq : q - a = -(r • u.val) := by rw [hu]; unfold a half; module
  have hc := magneticExtension_conformal hν hS h
  have hz := (bend_small hν hS h u hr (outside_smooth hc l hy ho a)).const_mul ((r ^ (2 * Δ))⁻¹)
  rw [mul_zero] at hz
  have ht : Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝[>] 0) :=
    (UniqueCFT.tendsto_pos_mul_zero hr).congr fun _ => mul_comm _ _
  have he := translate_exterior ho a
  have he' : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) :=
    by simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ)),
    eventually_nhdsWithin_of_eventually_nhds he,
    eventually_nhdsWithin_of_eventually_nhds (he'.eventually he)] with t ht' h₁ h₂ h₃
  rw [← hu, symmetric_difference hc l hy ho ht' hr h₁.2 hp hq h₂ h₃, mul_div_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
