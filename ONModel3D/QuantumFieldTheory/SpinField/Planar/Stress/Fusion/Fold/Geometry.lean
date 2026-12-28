module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Limit

/-!
# Physical neighborhoods for the two successive limits

The exterior is kept fixed while the inner triple contracts. At each
positive contraction factor the lattice mesh can then be taken small
enough to preserve the two unlike-charge separations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt tripleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open scoped Topology


variable {P N : List (Point 2)} {u v : Point 2} {b : ℝ} {d : ℕ}

theorem eventual_target (hs : (0 :: (P ++ N)).Nodup) (hd : P.length + N.length + 3 ≤ d) :
    ∀ᶠ H in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      Target k H H d (P.map (index k)) (N.map (index k)) := by
  obtain ⟨hn, hPN⟩ := List.nodup_cons.mp hs
  have hh : ∀ᶠ H in 𝓝 (0 : ℝ), ∀ y ∈ P ++ N, H < ‖y‖ := by
    refine (eventually_all_finite (P ++ N).finite_toSet).mpr fun y hy => ?_
    exact gt_mem_nhds (norm_pos_iff.mpr (by rintro rfl; exact hn hy))
  have hsep : ∀ᶠ H in 𝓝 (0 : ℝ), ∀ y ∈ P, ∀ z ∈ N, H < dist y z := by
    refine (eventually_all_finite P.finite_toSet).mpr fun y hy =>
      (eventually_all_finite N.finite_toSet).mpr fun z hz => ?_
    exact gt_mem_nhds (dist_pos.mpr (by rintro rfl; exact hPN.disjoint hy hz))
  filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds,
    hsep.filter_mono nhdsWithin_le_nhds] with H hH h₁ h₂
  change 0 < H at hH
  have hb : ∀ᶠ k in atTop, ∀ y ∈ P ++ N, H ≤ ‖point k (index k y)‖ :=
    (eventually_all_finite (P ++ N).finite_toSet).mpr fun y hy =>
      (representative_limit y).norm.eventually_const_le (h₁ y hy)
  have hp : ∀ᶠ k in atTop, ∀ y ∈ P, ∀ z ∈ N, H / 4 ≤ dist (point k (index k y)) (point k (index k z)) :=
    (eventually_all_finite P.finite_toSet).mpr fun y hy =>
      (eventually_all_finite N.finite_toSet).mpr fun z hz =>
        ((representative_limit y).dist (representative_limit z)).eventually_const_le
          (by linarith only [h₂ y hy z hz, hH])
  filter_upwards [hb, hp] with k hk hk'
  refine ⟨hH, le_rfl, by rw [List.length_map]; omega, by rw [List.length_map]; omega, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
    exact hk y (List.mem_append_left _ hy)
  · intro i hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
    exact hk y (List.mem_append_right _ hy)
  intro i hi j hj
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hj
  exact hk' y hy z hz

theorem scale_zero (x : Point 2) : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_smul] using
    (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).smul_const x

theorem eventual_nodup (hs : (0 :: (P ++ N)).Nodup) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (([0, s • u] ++ P) ++ ([s • v] ++ N)).Nodup := by
  have h0 := (List.nodup_cons.mp hs).1
  have hout : {y : Point 2 | y ∉ P ++ N} ∈ 𝓝 (0 : Point 2) :=
    (P ++ N).finite_toSet.isClosed.isOpen_compl.mem_nhds h0
  filter_upwards [self_mem_nhdsWithin, (scale_zero u).eventually hout,
    (scale_zero v).eventually hout] with s hs' h₁ h₂
  have hp : 0 < s := hs'
  have hne : s • v ≠ s • u :=
    (smul_right_injective _ hp.ne').ne huv.symm
  change (0 :: s • u :: (P ++ (s • v :: N))).Nodup
  have he (x : Point 2) : x ∈ P ++ (s • v :: N) ↔ x = s • v ∨ x ∈ P ++ N := by
    simp only [List.mem_append, List.mem_cons, or_left_comm]
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_middle.mpr (List.nodup_cons.mpr ⟨h₂, (List.nodup_cons.mp hs).2⟩)⟩⟩
  · rw [List.mem_cons, he]
    exact not_or.mpr ⟨(smul_ne_zero hp.ne' hu).symm,
      not_or.mpr ⟨(smul_ne_zero hp.ne' hv).symm, h0⟩⟩
  · rw [he]
    exact not_or.mpr ⟨hne.symm, h₁⟩

/-- Separation scale set by the two unlike pairs. -/
def separation (u v : Point 2) : ℝ := min ‖v‖ (dist u v)

theorem separation_pos (u : Point 2) (hv : v ≠ 0) (huv : u ≠ v) : 0 < separation u v :=
  lt_min (norm_pos_iff.mpr hv) (dist_pos.mpr huv)

theorem eventually_inside (hb : 0 < b) (x : Point 2) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop, Odd.Inside k b (index k (s • x)) := by
  have hs := (scale_zero x).norm
  rw [norm_zero] at hs
  filter_upwards [hs.eventually_lt_const (by positivity : 0 < b / 8)] with s hs'
  exact (representative_limit (s • x)).norm.eventually_le_const hs'

theorem eventual_inner (hb : 0 < b) (hv : v ≠ 0) (huv : u ≠ v) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s * separation u v ∧ s * separation u v ≤ b ∧
      ∀ᶠ k in atTop, Cluster.Inner k b (s * separation u v)
        (index k 0) (index k (s • u)) (index k (s • v)) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr := hid.mul_const (separation u v)
  rw [zero_mul] at hr
  filter_upwards [self_mem_nhdsWithin, hr.eventually_le_const hb,
    eventually_inside hb u, eventually_inside hb v] with s hs hs' hu' hv'
  have hp : 0 < s := hs
  have hd := mul_pos hp (separation_pos u hv huv)
  have ht : s * separation u v / 4 < s * separation u v := by linarith only [hd]
  have h₁ : s * separation u v / 4 < dist 0 (s • v) := by
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact ht.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le)
  have h₂ : s * separation u v / 4 < dist (s • u) (s • v) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← dist_eq_norm]
    exact ht.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le)
  have hzero := (representative_limit (0 : Point 2)).norm
  rw [norm_zero] at hzero
  refine ⟨hd, hs', ?_⟩
  filter_upwards [hzero.eventually_le_const (by positivity : 0 < b / 8), hu', hv',
    ((representative_limit _).dist (representative_limit _)).eventually_const_le h₁,
    ((representative_limit _).dist (representative_limit _)).eventually_const_le h₂]
    with k hk₀ hk₁ hk₂ h₁' h₂'
  exact ⟨hd, hs', hk₀, hk₁, hk₂, h₁', h₂'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold
end
