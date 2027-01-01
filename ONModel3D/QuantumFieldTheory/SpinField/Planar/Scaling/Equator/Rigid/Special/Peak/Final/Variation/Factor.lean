module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Multiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transport differentiates the affine profile. The remaining optical term
is multiplication by the codimension along the moving logarithmic length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open scoped Topology
open Equator.Quiet.Profile.Transport
variable {a : Velocity}

def transport (a : Velocity) (f : Point 2 → ℝ) (x : Point 2) :=
  -fderiv ℝ f x (a.value x)

theorem Stem.transport (h : Stem R H f) (ha : Motion R a) :
    Signal R (H*motion R) (Variation.transport a f) := by
  have hs (x) (hx : ‖x‖ > R) : Variation.transport a f x = 0 := by
    have he : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact h.support _ hy
    rw [Variation.transport,he.fderiv_eq]
    simp
  have hc : Continuous (Variation.transport a f) :=
    ((h.smooth.continuous_fderiv one_ne_zero).clm_apply (Ward.value_continuous a)).neg
  have hk : HasCompactSupport (Variation.transport a f) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Point 2) R) fun x hx => ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun he => hx (hs x he)
  have hl : LipschitzWith ⟨H,h.nonneg⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact h.slope x y
  have hh := h.nonneg
  refine ⟨⟨hc.integrable_of_hasCompactSupport hk,hk⟩,hs,fun x => ?_⟩
  rcases le_or_gt ‖x‖ R with hx|hx
  · rw [Variation.transport,abs_neg,← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm _).trans
      (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hl) (ha.value x hx) (norm_nonneg _) hh)
  rw [hs x hx,abs_zero]
  unfold motion
  positivity

theorem Stem.weight (h : Stem R H f) (ha : Motion R a) :
    Signal R (H*motion R) (a.weight * f) := by
  have hh := h.nonneg
  refine ⟨compact_mul h.signal.compact (Ward.weight_continuous a),
    fun x hx => by simp [h.support x hx],fun x => ?_⟩
  rcases le_or_gt ‖x‖ R with hx|hx
  · rw [Pi.mul_apply,abs_mul,mul_comm]
    exact mul_le_mul (h.bound x) (ha.weight x hx) (abs_nonneg _) hh
  rw [Pi.mul_apply,h.support x hx,mul_zero,abs_zero]
  unfold motion
  positivity

theorem variation_eq (F : Frame) (hf : Stem R H f) (hg : Stem R H g)
    (a : Velocity) (ω b : Point 2 → ℝ) (t : ℝ) :
    Ward.variation F a (affine f g t) (affine ω b t) =
      affine (transport a f) (transport a g) t -
      load F.ν (fun x => F.t + ω x) b (a.weight*f) (a.weight*g) t := by
  funext x
  have h₁ := hf.smooth.differentiable one_ne_zero x
  have h₂ := hg.smooth.differentiable one_ne_zero x
  simp only [Ward.variation,affine,transport,load,lamp,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,
    Pi.mul_apply,smul_eq_mul,fderiv_add h₁ (h₂.const_smul t),fderiv_const_smul h₂ t,
    _root_.add_apply,_root_.smul_apply,← add_assoc]
  ring

def variationCost (R A : ℝ) (n : ℕ) (K H : ℝ) :=
  let m := H*motion R
  (K*m + K*m) + (fee A n K m + fee A n K m)

theorem Reader.variation (h : Reader R K J) (hν : IsFreeBoundaryState betaChi F.ν)
    (ha : Uniform F.ν (n+1) A) (ho : Continuous ω) (hb : Continuous b)
    (hb' : ∀ x, |b x| ≤ 1) (hf : Stem R H f) (hg : Stem R H g) (hv : Motion R a) :
    Jet (n+1) (variationCost R A n K H)
      (fun t => J (Ward.variation F a (affine f g t) (affine ω b t)) t) := by
  have h₁ := hf.transport hv
  have h₂ := hg.transport hv
  have h₃ := hf.weight hv
  have h₄ := hg.weight hv
  have h₅ := h.load hν ha ((continuous_const (y := F.t)).add ho) hb hb' h₃ h₄
  refine (((Jet.of_series (h.series h₁)).add
    (Jet.of_series (h.series h₂)).times).sub h₅).congr fun t _ => ?_
  have hc := lamp_continuous hν ((continuous_const (y := F.t)).add ho) hb t
  have hl : CompactSource (Variation.load F.ν (fun x => F.t + ω x) b (a.weight*f) (a.weight*g) t) :=
    compact_mul (Source.Expansion.compact h₃.compact h₄.compact t) hc
  rw [variation_eq F hf hg,
    h.sub (Source.Expansion.compact h₁.compact h₂.compact t) hl,
    affine,h.add h₁.compact (compact_scale h₂.compact _),h.scale]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
