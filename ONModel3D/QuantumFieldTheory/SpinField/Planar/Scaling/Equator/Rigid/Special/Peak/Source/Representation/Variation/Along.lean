module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Variation.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the truncated affine direction inside the same positive segment as the full logarithmic derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology ContDiff

open Motion (SmoothTest)
open Optics (intensity window Whole)
open Surface (delta delta_zero)
variable {u : Ultrafilter ℕ} {F : ℕ → Frame} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {a x l q c : ℕ → ℝ} {C d κ : ℝ} {φ : ℝ → ℝ}
    {L D g : Point 2 → ℝ} {y : Point 2} {w : ℕ → Site}

open Expansion (affine Along)
open Surface (segment_mem ratio_bound applied window_affine)

theorem along (hu : (u : Filter ℕ) ≤ atTop)
    (hy : Tendsto (fun i => (F i).position (w i)) u (𝓝 y))
    (hp : Whole (intensity d L)) (hl : ContDiff ℝ 1 L)
    (hd : SmoothTest D) (h₀ : D 0 = 0) (he : ∀ᶠ i in u, D ((F i).position (w i)) = 0)
    (hc : Tendsto c u (𝓝 0)) (hpos : ∀ᶠ i in u, 0 < c i) :
    ∃ κ > (0:ℝ), ∃ B, Along u F w B (window (intensity d L))
      ((2*κ) • test (delta d L D 0) c) (intensity d L) ((2*κ) • delta d L D 0) := by
  obtain ⟨M,hM,hm⟩ := hp
  obtain ⟨R,hR⟩ := hd.2
  obtain ⟨κ,hκ,hk⟩ := ratio_bound d R
  let g := (2*κ) • delta d L D 0
  have hg : ContDiff ℝ 1 g := by
    have hr : delta d L D 0 = fun x => intensity d L x * (-d*D x) := funext (delta_zero d L D)
    unfold g
    rw [hr]
    exact (((contDiff_const.mul hl).exp).mul
      (contDiff_const.mul (hd.1.of_le (by simp)))).const_smul (2*κ)
  have hv : (2*κ) • test (delta d L D 0) c = test g c := by
    funext i y
    simp only [test,window,trim,g,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hg₀ : g 0 = 0 := by simp [g,delta_zero,h₀]
  have hi : ContDiff ℝ 1 (intensity d L) := (contDiff_const.mul hl).exp
  have ho : Tendsto (0 : ℕ → Point 2) u (𝓝 0) := tendsto_const_nhds
  refine ⟨κ,hκ,2*M,?_⟩
  rw [hv]
  refine ⟨?_,Optics.window_tracks hu hi.continuous,test_tracks hu hg.continuous hg₀ hc hpos,
    Optics.window_varies hu hi ho,test_varies hu hg ho (.of_forall fun _ => hg₀),
    Optics.window_varies hu hi hy,test_varies hu hg hy ?_⟩
  · filter_upwards with i t ht
    rw [test,← window_affine]
    refine applied (by positivity) (hi.continuous.add
      ((trim_continuous hg.continuous _).const_smul _)).measurable (fun q => ?_) i
    have ht' : |t*(1-cut (c i) q)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cut_mem ..).2)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (cut_mem ..).1)).trans ht
    have hb := segment_mem (L := L) (D := D) (hk (by norm_num : |(0:ℝ)| ≤ 1) (hR q)) ht'
    change affine (intensity d L) (trim g (c i)) t q ∈ Icc 0 (2*M*Decay.density q)
    rw [show affine (intensity d L) (trim g (c i)) t q =
        affine (intensity d L) g (t*(1-cut (c i) q)) q by
          simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,trim]
          ring]
    refine ⟨hb.1,hb.2.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm.bound q)) (by norm_num)
  filter_upwards [he] with i hi'
  simp [g,delta_zero,hi']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
