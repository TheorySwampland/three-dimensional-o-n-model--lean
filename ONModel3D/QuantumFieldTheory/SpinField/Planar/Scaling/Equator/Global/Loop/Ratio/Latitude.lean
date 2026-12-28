module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Patch
import Mathlib.Analysis.Real.Pi.Bounds

/-! Use one smooth latitude test throughout. The orbit radius to
active radius ratio determines which of the planar experiments to
read at each point of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep


def radius (z : ℝ × ℝ) : ℝ := sin z.1 / sin z.2 - 1

theorem radius_mem {z : ℝ × ℝ} (hz : z ∈ patch) : radius z ∈ Ioo (1/2 : ℝ) 2 := by
  obtain ⟨hl,hu⟩ := ratio_mem hz
  unfold radius
  constructor <;> linarith only [hl,hu]

theorem continuous_radius : ContinuousOn radius patch := by
  have h : ∀ z ∈ patch, sin z.2 ≠ 0 := by
    intro z hz
    obtain ⟨_,hl,hu⟩ := hz
    exact (sin_pos_of_pos_of_lt_pi (by linarith only [hl])
      (by linarith only [hu,pi_gt_three])).ne'
  exact (((continuous_sin.comp continuous_fst).continuousOn).div
    (continuous_sin.comp continuous_snd).continuousOn h).sub continuousOn_const

variable {η : ℝ × ℝ → ℝ} {S : Finset Sweep.Site → ℝ} {I : Set ℝ}
    {r : ℕ → ℝ} {M A q : ℝ} {n : ℕ}

theorem range_compact (h : Weight η) (hp : tsupport η ⊆ patch) :
    IsCompact (radius '' tsupport η) ∧ radius '' tsupport η ⊆ Ioo (1/2 : ℝ) 2 :=
  ⟨h.compact.image_of_continuousOn (continuous_radius.mono hp),
    image_subset_iff.mpr fun _ hz => radius_mem (hp hz)⟩

namespace Measurement

variable (a : Measurement S r I)

def vacuum (η : ℝ × ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  η z * a.reading n (radius z)

theorem integrable_vacuum (hb : SiteBound S M) (h : Weight η)
    (hp : tsupport η ⊆ patch) (hi : MapsTo radius (tsupport η) I) (hn : 0 < n) :
    Integrable (a.vacuum η n) := by
  have hc : ContinuousOn (a.vacuum η n) (tsupport η) :=
    h.smooth.continuous.continuousOn.mul ((a.continuous hb hn).comp
      (continuous_radius.mono hp) hi)
  exact (hc.integrableOn_compact h.compact).integrable_of_forall_notMem_eq_zero
    fun _ hz => by rw [vacuum, image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem vacuum_limit (hs : StripEntropy S M) (ha : a.Budget A) (hq : Averaged I a.reading q)
    (h : Weight η) (hp : tsupport η ⊆ patch) (hi : MapsTo radius (tsupport η) I)
    (hnn : 0 ≤ η) : Tendsto (fun n => ∫ z, a.vacuum η n z) atTop (𝓝 (2*q)) := by
  have hm := integrable_of_integral_eq_one h.mass
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (vanish A)
  filter_upwards [a.estimate hs ha hq,eventually_gt_atTop 0] with n hn hn'
  have he : (∫ z, η z * (2*q)) = 2*q := by rw [integral_mul_const,h.mass,one_mul]
  rw [← he, ← integral_sub (a.integrable_vacuum hs.site h hp hi hn') (hm.mul_const _)]
  have hb : (∫ z, η z * remainder A n) = remainder A n := by
    rw [integral_mul_const,h.mass,one_mul]
  refine le_trans (norm_integral_le_of_norm_le (hm.mul_const _) ?_) hb.le
  filter_upwards with z
  by_cases hz : z ∈ tsupport η
  · obtain ⟨hl,hu⟩ := hn _ (hi hz)
    rw [vacuum, ← mul_sub, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn z) hl)]
    exact mul_le_mul_of_nonneg_left hu (hnn z)
  simp [vacuum,image_eq_zero_of_notMem_tsupport hz]

end Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio
end
