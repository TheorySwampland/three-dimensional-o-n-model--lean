module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Radial.Linear
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The two opposite positive rays converge to a signed smooth reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology ContDiff

variable {d c Δ : ℝ} {n i : ℕ}

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {ψ χ : Plane → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

def half (d : ℝ) (n i : ℕ) (θ : ℝ) := leaf i ((upper d n).cut i) θ

theorem half_bound (d : ℝ) (n i : ℕ) (θ : ℝ) (p : Plane) :
    |half d n i θ p| ≤ 1 * base d p := by
  have hw := ((upper d n).window i).window
  rw [half,abs_of_nonneg (leaf_nonneg hw.2 _ _ _)]
  exact leaf_le hw.2 (bound d n i) _ _ _

theorem signed_bound (d : ℝ) (n : ℕ) (p : Plane) :
    |signed d n p| ≤ 1 * base d p := by
  rw [signed,abs_mul,abs_of_nonneg (show 0 ≤ valueAt d n p from (upper d n).nonneg _),base,one_mul]
  exact mul_le_mul (PiLp.norm_apply_le p 1)
    (by simpa only [valueAt,one_mul,Sphere.weight,leafPoint_radius] using (upper d n).le (leafPoint 0 p))
    ((upper d n).nonneg _) (norm_nonneg _)

theorem signed_eventually (d : ℝ) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (p : Plane) :
    ∀ᶠ i in atTop, half d n i θ p - half d n i θ (reversePlane p) = signed d n p := by
  filter_upwards [flat d n hθ p,flat d n hθ (reversePlane p)] with i hi hj
  rw [half,hi,hj,reversePlane_one,reverse_value,← sub_mul,signed]
  rcases le_total (p 1) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

include hu

variable (hΔ : Δ ∈ Ioo (0:ℝ) 1)
include hΔ

theorem common {Z : ℕ → ℝ → Lp ℝ 2 Q.toMeasure}
    (hZ : ∀ i θ, RayReading hm c (half (3-Δ) n i θ) (Z i θ)) :
    ∃ x : Lp ℝ 2 Q.toMeasure, ∀ θ ∈ Ioo 0 π, Tendsto (fun i => Z i θ) atTop (𝓝 x) := by
  have hh {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {i j : ι → ℕ}
      (hi : Tendsto i l atTop) (hj : Tendsto j l atTop)
      {a b : ℝ} (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
      Tendsto (fun k => dist (Z (i k) a) (Z (j k) b)) l (𝓝 0) := by
    refine RayReading.dist_tendsto hu hΔ (A := 1+1) (fun k => hZ (i k) a)
      (fun k => hZ (j k) b) (fun k p => (abs_sub _ _).trans
        ((add_le_add (half_bound ..) (half_bound ..)).trans_eq (add_mul ..).symm)) ?_
    intro p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hi.eventually (flat (3-Δ) n ha p),hj.eventually (flat (3-Δ) n hb p)]
      with k h₁ h₂
    simp only [half,h₁,h₂,sub_self]
  have hm : π/2 ∈ Ioo (0:ℝ) π := ⟨pi_div_two_pos,half_lt_self pi_pos⟩
  have hc : CauchySeq fun i => Z i (π/2) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
    exact hh tendsto_fst tendsto_snd hm hm
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,fun θ hθ => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have ha := (hh tendsto_id tendsto_id hθ hm).add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [zero_add] at ha
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => dist_triangle _ (Z i (π/2)) _) ha

theorem signed_limit (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (b : Reads hm c) {Z : ℕ → Lp ℝ 2 Q.toMeasure} {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hZ : ∀ i, RayReading hm c (half (3-Δ) n i θ) (Z i)) (hx : Tendsto Z atTop (𝓝 X)) :
    RayReading hm c (signed (3-Δ) n) (X - Tangent.opposite ht X) := by
  obtain ⟨Y,hY⟩ := b _ (signed_smooth (3-Δ) n) (signed_compact _ _)
  have hy : Tendsto (fun i => Z i - Tangent.opposite ht (Z i)) atTop (𝓝 Y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine RayReading.dist_tendsto hu hΔ (A := 1+1+1)
      (fun i => sub hu b (hZ i) (mirror ht (hZ i))) (fun _ => hY) ?_ ?_
    · intro i p
      rw [Pi.sub_apply,Function.comp_apply,add_mul,add_mul]
      have he := half_bound (3-Δ) n i θ (reversePlane p)
      rw [base,reverse_norm,← base] at he
      exact (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add (half_bound ..) he))
        (signed_bound ..))
    intro p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [signed_eventually (3-Δ) n hθ p] with i hi
    rw [Pi.sub_apply,Function.comp_apply,hi,sub_self]
  have hz := hx.sub (((Lp.isometry_compMeasurePreserving (ht π)).continuous.tendsto X).comp hx)
  have he : X - Tangent.opposite ht X = Y := tendsto_nhds_unique hz hy
  rwa [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial
end
