module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Growth

/-! Euclidean ball masses of a positive Yukawa mixture. Dilation gives the weak scale comparison and relates these masses to the cubes used on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter QFTInfra.Foundation
open Harmonic (Magnetic.length)
open Harmonic.Spectrum (Yukawa)
open Height.Wave (Space)
open scoped Topology Pointwise

variable {g : Point 2 → ℝ} {μ : Measure ℝ} {X : Point 2} {c s t : ℝ}

theorem length_smul (hc : 0 ≤ c) (X : Point 2) :
    Harmonic.Magnetic.length (c • X) = c * Harmonic.Magnetic.length X := by
  rw [Harmonic.Magnetic.length,WithLp.toLp_smul,norm_smul,Real.norm_of_nonneg hc]
  rfl

theorem nonneg (h : Yukawa g μ) (hx : X ≠ 0) : 0 ≤ g X := by
  have hl := Harmonic.Magnetic.length_pos hx
  rw [h.value hx]
  exact integral_nonneg fun m => by positivity

theorem dilate (h : Yukawa g μ) (hx : X ≠ 0) (hc : 1 ≤ c) : c * g (c • X) ≤ g X := by
  have hp := zero_lt_one.trans_le hc
  have hl := Harmonic.Magnetic.length_pos hx
  have hi (s : ℝ) (hs : 0 < s) (d : ℝ) :
      Integrable (fun m => Real.exp (-(s*m))/d) μ := (h.integrable s hs).div_const d
  rw [h.value hx,h.value (smul_ne_zero hp.ne' hx),length_smul hp.le,← integral_const_mul]
  refine integral_mono_ae ((hi _ (by positivity) _).const_mul c) (hi _ hl _)
    (h.nonneg.mono fun m hm => ?_)
  dsimp only
  rw [show c * (Real.exp (-(c*Harmonic.Magnetic.length X*m))/(c*Harmonic.Magnetic.length X)) =
    Real.exp (-(c*Harmonic.Magnetic.length X*m))/Harmonic.Magnetic.length X by field_simp]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) hl.le
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl.le hc) hm

def lift (g : Point 2 → ℝ) (x : Space) : ℝ := g x.ofLp

theorem ofLp_ne {x : Space} (hx : x ≠ 0) : x.ofLp ≠ 0 := by
  intro h
  exact hx (WithLp.ofLp_injective 2 h)

theorem off_zero : ∀ᵐ x : Space, x ≠ 0 := by
  simp [ae_iff]

def ball (U : Space → ℝ) (t : ℝ) : ℝ := ∫ x in Metric.ball (0:Space) t, U x

theorem ball_nonneg (h : Yukawa g μ) (t : ℝ) : 0 ≤ ball (lift g) t :=
  setIntegral_nonneg_of_ae (off_zero.mono fun _ hx => nonneg h (ofLp_ne hx))

theorem ball_mono (h : Yukawa g μ) (hi : ∀ t, IntegrableOn (lift g) (Metric.ball 0 t))
    (hs : s ≤ t) : ball (lift g) s ≤ ball (lift g) t :=
  setIntegral_mono_set (hi t) (ae_restrict_of_ae (off_zero.mono fun _ hx => nonneg h (ofLp_ne hx)))
    (.of_forall fun _ hx => Metric.ball_subset_ball hs hx)

theorem ball_scale (h : Yukawa g μ) (hi : ∀ t, IntegrableOn (lift g) (Metric.ball 0 t))
    (hc : 1 ≤ c) (t : ℝ) : ball (lift g) (c*t) ≤ c^2 * ball (lift g) t := by
  have hp := zero_lt_one.trans_le hc
  have hs : c • Metric.ball (0:Space) t = Metric.ball 0 (c*t) := by
    rw [smul_ball hp.ne',smul_zero,Real.norm_of_nonneg hp.le]
  have he := Measure.setIntegral_comp_smul_of_pos (volume : Measure Space) (lift g)
    (Metric.ball (0:Space) t) hp
  rw [hs,finrank_euclideanSpace_fin,smul_eq_mul,inv_mul_eq_div,eq_div_iff (by positivity)] at he
  have hj : IntegrableOn (fun x => lift g (c • x)) (Metric.ball 0 t) := by
    have hh := ((hi (c*t)).integrable_indicator measurableSet_ball).comp_smul hp.ne'
    refine (integrable_indicator_iff measurableSet_ball).mp (hh.congr (.of_forall fun x => ?_))
    have hm : c • x ∈ Metric.ball (0:Space) (c*t) ↔ x ∈ Metric.ball (0:Space) t := by
      rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hp.le,mul_lt_mul_iff_right₀ hp]
    dsimp only
    by_cases hx : x ∈ Metric.ball (0:Space) t
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (hm.mpr hx)]
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (fun h => hx (hm.mp h))]
  have hb : (∫ x in Metric.ball (0:Space) t, lift g (c • x)) ≤ ball (lift g) t / c := by
    rw [ball,← integral_div]
    refine integral_mono_ae hj ((hi t).div_const c) (ae_restrict_of_ae (off_zero.mono fun x hx => ?_))
    rw [le_div_iff₀' hp]
    exact dilate h (ofLp_ne hx) hc
  rw [ball,← he]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
