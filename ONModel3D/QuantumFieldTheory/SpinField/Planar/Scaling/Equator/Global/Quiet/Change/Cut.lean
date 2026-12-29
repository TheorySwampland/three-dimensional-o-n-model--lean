module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip.Receipt.Angle
import Mathlib.Tactic.Linarith

/-! A one-sided change of angle moves every retained pressure
in the same direction. A smaller cutoff sees a smaller increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop
open Time.Fixed

variable {S : Finset Sweep.Site → ℝ} {p q : ℝ → ℝ}
    {M a u b c r R X : ℝ}

theorem portion (S : Finset Sweep.Site → ℝ) (r : ℝ)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ π)
    (hp : IntegrableOn p (Icc 0 u)) (hq : IntegrableOn q (Icc 0 u))
    (h : ∀ θ ∈ Icc 0 u, p θ ≤ q θ) :
    clip S r a p - clip S r a q ∈ Icc 0 (clip S r u p - clip S r u q) := by
  have hsub : Icc 0 a ⊆ Icc 0 u := Icc_subset_Icc_right hau
  have hu' := ha.trans hau
  have hi := sine_integrable hu' (hq.sub hp)
  have hn : ∀ θ ∈ Icc 0 u, 0 ≤ sin θ * (q θ - p θ) :=
    fun θ hθ => mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hu))
      (sub_nonneg.mpr (h θ hθ))
  rw [clip_sub S r ha (hp.mono_set hsub) (hq.mono_set hsub),clip_sub S r hu' hp hq]
  refine ⟨mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ha
    fun θ hθ => hn θ (hsub hθ)),?_⟩
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl
    ha hau ?_ hi) (sq_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact hn θ (Ioc_subset_Icc_self hθ)

def cross (S : Finset Sweep.Site → ℝ) (r R b c θ : ℝ) :=
  TwoSided.pressure S (Shoulder.joint r b R c)
    (-Shoulder.point r b (Shoulder.rise r θ))

theorem cross_integrable (hs : StripEntropy S M) (r R b c u : ℝ) :
    IntegrableOn (cross S r R b c) (Icc 0 u) := by
  have hm : Measurable (cross S r R b c) :=
    TwoSided.measurable_pressure S (Shoulder.measurable_joint measurable_const
      measurable_const measurable_const measurable_const)
      (Shoulder.measurable_point measurable_const measurable_const
      (Shoulder.measurable_rise measurable_const measurable_id)).neg
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (.of_forall fun _ => TwoSided.pressure_bound hs.site ..)

theorem at_left (hs : StripEntropy S M) (hR : 0 < R)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < π) (r θ : ℝ) :
    cross S r R b c θ ≤ Chord.mixed S r R b θ :=
  TwoSided.pressure_antitone hs.submod hs.site (Shoulder.joint_measurableSet ..)
    (Shoulder.joint_measurableSet ..) (union_subset_union Subset.rfl
      (Shoulder.added_mono hR hb hbc hc)) _

theorem at_right (hs : StripEntropy S M) (hr : 0 < r)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < π) (R : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 b) : cross S r R b c θ ≤ Chord.mixed S r R c θ := by
  rw [cross,Chord.mixed,Shoulder.point_rise hr.le (hbc.trans_lt hc) hθ,
    Shoulder.point_rise hr.le hc (Icc_subset_Icc_right hbc hθ)]
  exact TwoSided.pressure_antitone hs.submod hs.site (Shoulder.joint_measurableSet ..)
    (Shoulder.joint_measurableSet ..) (union_subset_union
      (Shoulder.left_antitone r hb hbc hc) Subset.rfl) _

theorem outside (hs : StripEntropy S M) (hr : 0 < r)
    (hb : 0 < b) (hbc : b ≤ c) (hc : c < π) (X : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 b) : Chord.same S r X b θ ≤ Chord.same S r X c θ := by
  rw [Chord.same,Chord.same,Shoulder.point_rise hr.le (hbc.trans_lt hc) hθ,
    Shoulder.point_rise hr.le hc (Icc_subset_Icc_right hbc hθ)]
  exact TwoSided.pressure_antitone hs.submod hs.site (Chord.joined_measurableSet ..)
    (Chord.joined_measurableSet ..) (Same.angle_anti hb hbc hc hb hbc hc) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
end
