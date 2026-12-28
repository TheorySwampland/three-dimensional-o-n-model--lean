module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound

/-!
# Suppression of higher charge

With more than one excess positive leg the Wick estimate spends
the small-scale singularity on the internal negative legs alone.
The remaining positive power of the contraction scale sends the
normalized reading to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open Fold (Words aggregate value anchor one)
open scoped Topology

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {A B P N P' N' : List (Point 2)} {b H D : ℝ} {d : ℕ}

private theorem far {n : ℕ} {i j : Site} (hH : 0 < H)
    (hi : Scaling.Collision.Odd.Inside n H i) (hj : H ≤ ‖point n j‖) :
    H / 4 ≤ dist (point n i) (point n j) := by
  unfold Scaling.Collision.Odd.Inside at hi
  rw [dist_eq_norm]
  linarith only [hH,hi,hj,(abs_le.mp (abs_norm_sub_norm_le (point n i) (point n j))).1]

private theorem weighted {n : ℕ} {X Y P N : List Site} {t r : ℝ}
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hd : ∀ y ∈ Y, y ∉ N)
    (h₁ : ∀ i ∈ X ++ P, ∀ j ∈ Y, Ring.link ν z n i j ≤ t)
    (h₂ : ∀ i ∈ X ++ P, ∀ j ∈ N, Ring.link ν z n i j ≤ r) :
    |Cloud.site ν z n (X ++ P) (Y ++ N)| ≤
      ((X.length + P.length).factorial : ℝ) * (t ^ Y.length * r ^ N.length) := by
  let f (j : Site) := if j ∈ N then r else t
  have hf : 0 ≤ f := fun j => by
    change 0 ≤ f j
    dsimp only [f]
    split <;> assumption
  have hY : Y.map f = Y.map (fun _ => t) :=
    List.map_congr_left fun j hj => ite_eq_right (hd j hj)
  have hN : N.map f = N.map (fun _ => r) :=
    List.map_congr_left fun j hj => ite_eq_left hj
  have hb := Cloud.site_bound hν z n (X ++ P) (Y ++ N) (fun _ => 1) f
    (fun _ => zero_le_one) hf (fun i hi j hj => by
      rw [one_mul]
      rcases List.mem_append.mp hj with hj | hj
      · rw [show f j = t from ite_eq_right (hd j hj)]
        exact h₁ i hi j hj
      rw [show f j = r from ite_eq_left hj]
      exact h₂ i hi j hj)
  rw [abs_of_nonneg (Cloud.site_nonneg hν ..)]
  simpa only [List.map_append, hY,hN,List.prod_append,List.map_const', List.prod_replicate,
    one_pow,mul_one,List.length_append] using hb

private theorem lattice_bound (hr : Ring.Control ν z (homogeneous Δ)) (hH : 0 < H)
    (hD : 0 < D) (hd : D ≤ H) :
    ∀ᶠ k in atTop, ∀ {X Y P N : List Site}, Target k H H d P N → Close k H D X Y →
      |Cloud.site ν z k (X ++ P) (Y ++ N)| ≤ ((X.length + P.length).factorial : ℝ) *
        ((256 * factor Δ D)^Y.length * (256 * factor Δ H)^N.length) := by
  filter_upwards [show ∀ᶠ k in atTop, _ from Cluster.separated_link hr hD,
    show ∀ᶠ k in atTop, _ from Cluster.separated_link hr hH] with k h₁ h₂ X Y P N hp hx
  have ht := Ring.factor_pos Δ hD
  have hu := Ring.factor_pos Δ hH
  refine weighted hr.free (by positivity) (by positivity) ?_ ?_ ?_
  · intro j hj hj'
    have h := far hH (hx.minus j hj) (hp.right j hj')
    rw [dist_self] at h
    linarith
  · intro i hi j hj
    refine (le_abs_self _).trans (h₁ i j ?_)
    rcases List.mem_append.mp hi with hi | hi
    · exact hx.cross i hi j hj
    rw [dist_comm]
    exact (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 4)).trans
      (far hH (hx.minus j hj) (hp.left i hi))
  intro i hi j hj
  refine (le_abs_self _).trans (h₂ i j ?_)
  rcases List.mem_append.mp hi with hi | hi
  · exact far hH (hx.plus i hi) (hp.right j hj)
  exact hp.plain i hi j hj

theorem high_limit (hc : Channel ν z K Δ c) (hΔ : 0 < Δ)
    (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup)
    (hlen : B.length + 1 < A.length) :
    Tendsto (fun s : ℝ => s ^ (((A.length:ℝ)+B.length-1) * Δ) *
      reading K c (shrink s A ++ P) (shrink s B ++ N)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,hD,hsep⟩ := separation ha
  let d := P.length + N.length + 3
  obtain ⟨H,hH,ht⟩ := ((show ∀ᶠ H : ℝ in 𝓝[>] 0, 0 < H from self_mem_nhdsWithin).and
    (Fold.eventual_target hs (d := d) le_rfl)).exists
  let C := ((A.length + P.length).factorial : ℝ) *
    ((256 * factor Δ D)^B.length * (256 * factor Δ H)^N.length)
  have hpow : 0 < ((A.length : ℝ) - B.length - 1) * Δ := by
    have hlen' : (B.length : ℝ) + 1 < A.length := by exact_mod_cast hlen
    exact mul_pos (by linarith) hΔ
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (hid.rpow_const (p := ((A.length : ℝ) - B.length - 1) * Δ)
    (Or.inr hpow.le)).mul_const C
  rw [Real.zero_rpow hpow.ne',zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, distinct ha hs,eventual_close hH hD hsep]
    with s hs' hi hcl
  change 0 < s at hs'
  obtain ⟨hu,hu',hg⟩ := hcl
  have hb : |reading K c (shrink s A ++ P) (shrink s B ++ N)| ≤
      ((A.length + P.length).factorial : ℝ) *
        ((256 * factor Δ (s * D))^B.length * (256 * factor Δ H)^N.length) := by
    refine le_of_tendsto (hc.site_limit hi representative_limit).abs ?_
    filter_upwards [ht,hg,lattice_bound (d := d) (hc.regular.control hc.grid) hH hu hu']
      with k ht' hg' hb'
    have hh := hb' ht' hg'
    rw [sites_length,sites_length,List.length_map,List.length_map] at hh
    simpa only [List.map_append,sites] using hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs' _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hs' _).le).trans_eq ?_
  have he : factor Δ (s * D) = s ^ (-(2 * Δ)) * factor Δ D := by
    rw [factor, Real.mul_rpow hs'.le hD.le, factor,neg_mul]
  have hmul : s ^ (((A.length : ℝ) + B.length - 1) * Δ) * (s ^ (-(2 * Δ))) ^ B.length =
      s ^ (((A.length : ℝ) - B.length - 1) * Δ) := by
    rw [← Real.rpow_mul_natCast hs'.le,← Real.rpow_add hs']
    congr 1
    ring
  unfold C
  rw [he,← hmul]
  simp only [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
