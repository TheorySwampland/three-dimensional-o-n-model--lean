module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral.Envelope
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-point kernel is integrable against the full stereographic
source. This bound is independent of both the outer cutoff and the
distance from the reflecting plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Critical.Interaction Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open scoped Topology

variable {d Δ : ℝ}

theorem weight_integrable (hd : 3/2 < d) : Integrable (weight d) := by
  have hr : (Module.finrank ℝ (Point 2) : ℝ) < 2*d := by
    simp only [show Module.finrank ℝ (Point 2) = 3 from by simp [Point],Nat.cast_ofNat]
    linarith
  have he := integrable_rpow_neg_one_add_norm_sq (μ := volume) hr
  refine (he.const_mul ((1/4 : ℝ)^(-d))).mono'
    (smooth_weight d).continuous.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos d x),
    show -(2*d)/2 = -d by ring, ← Real.mul_rpow (by norm_num) (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  linarith only [pow_le_pow_left₀ (norm_nonneg x) (Collision.norm_le_radius x) 2]

def envelope (Δ : ℝ) (x : Point 2 × Point 2) : ℝ :=
  (1 + ‖x.1-x.2‖ ^ (-(2*Δ))) * weight (3-Δ) x.1 * weight (3-Δ) x.2

theorem envelope_integrable (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) : Integrable (envelope Δ) := by
  have hd : 3/2 < 3-Δ := by linarith only [hΔ.2]
  have hi := weight_integrable hd
  have hm := (smooth_weight (3-Δ)).continuous.measurable
  refine Collision.integrable_envelope_of (by linarith only [hΔ.1]) (by linarith only [hΔ.2])
    hi hi hm hm (C := 1) (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
  exact weight_le (by linarith) _

theorem kernel_le (hΔ : 0 < Δ) (x y : Point 2) :
    Collision.powerKernel Δ x y ≤ 1 + ‖x-y‖ ^ (-(2*Δ)) := by
  rw [Collision.powerKernel, neg_mul]
  by_cases hu : x-y = 0
  · rw [hu]
    simp [radius]
  refine (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hu) (Collision.norm_le_radius _)
    (by linarith : -(2*Δ) ≤ 0)).trans (le_add_of_nonneg_left zero_le_one)

def pair (Δ : ℝ) (m n : ℕ) (x : Point 2 × Point 2) : ℝ :=
  Collision.powerKernel Δ x.1 x.2 * test (3-Δ) m x.1 * test (3-Δ) n x.2

theorem pair_le (hΔ : 0 < Δ) (m n : ℕ) (x : Point 2 × Point 2) :
    ‖pair Δ m n x‖ ≤ envelope Δ x := by
  have hk : 0 ≤ Collision.powerKernel Δ x.1 x.2 :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hf := (valid (3-Δ) m).2 x.1
  have hg := (valid (3-Δ) n).2 x.2
  rw [pair,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hk hf) hg)]
  exact mul_le_mul (mul_le_mul (kernel_le hΔ _ _) (le_weight _ _ _) hf (by positivity))
    (le_weight _ _ _) hg (mul_nonneg (by positivity) (weight_pos _ _).le)

theorem pair_integrable (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (m n : ℕ) :
    Integrable (pair Δ m n) :=
  (envelope_integrable hΔ).mono' (Measurable.aestronglyMeasurable (by
    have ha := (test (3-Δ) m).continuous.measurable
    have hb := (test (3-Δ) n).continuous.measurable
    unfold pair Collision.powerKernel radius
    exact ((Measurable.pow_const (by fun_prop) _).mul (ha.comp measurable_fst)).mul
      (hb.comp measurable_snd)))
    (.of_forall (pair_le hΔ.1 _ _))

def variance (Δ : ℝ) : ℝ :=
  let F := Recovery.Plane.future.indicator (weight (3-Δ))
  ∫ x : Point 2 × Point 2, Collision.powerKernel Δ x.1 x.2 * F x.1 * F x.2

theorem pair_limit (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {m n : ι → ℕ} (hm : Tendsto m l atTop)
    (hn : Tendsto n l atTop) :
    Tendsto (fun i => ∫ x, pair Δ (m i) (n i) x) l (𝓝 (variance Δ)) := by
  unfold variance
  refine tendsto_integral_filter_of_dominated_convergence (envelope Δ)
    (.of_forall fun _ => (pair_integrable hΔ _ _).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall (pair_le hΔ.1 _ _)) (envelope_integrable hΔ) ?_
  filter_upwards with x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm.eventually (exhaust (3-Δ) x.1),hn.eventually (exhaust (3-Δ) x.2)]
    with i hi hj
  rw [pair,hi,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
