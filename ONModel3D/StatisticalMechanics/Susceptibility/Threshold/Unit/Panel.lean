module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Scaled.Panel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Scaled.Panel

/-! Compress the rounded lattice wall at a fixed physical multiple of the
original mesh. The inner radius of its magnetic shell can be taken
arbitrarily close to the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Equator.Window
open Planar.Recovery (location)
open Planar.Recovery.Block
open Bond (radius_sample)
open Bond.Single (shell)
open Bond.Single.Barrier (clearance Competes)
open QFTInfra.Foundation (Point)

variable {ν : Bond.State} {d r : ℝ} {m n : ℕ}

private def band (t : Spacing) (r : ℝ) : Set (Point 2) :=
  {x | (r+clearance r/2)*t.val ≤ radius x ∧ radius x ≤ 3*t.val/8}

private theorem band_compact (t : Spacing) (r : ℝ) : IsCompact (band t r) := by
  have hc : IsClosed (band t r) :=
    (isClosed_le continuous_const Collision.radius_continuous).inter
      (isClosed_le Collision.radius_continuous continuous_const)
  refine (isCompact_closedBall (0 : Point 2) (3*t.val/8)).of_isClosed_subset hc fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Collision.norm_le_radius x).trans hx.2

private theorem band_subset (t : Spacing) (hr : 3/16 < r) (hr' : r < 1/4) :
    band t r ⊆ shell (4*(r*t.val)) := by
  intro x hx
  have hl : (r+clearance r/2)*t.val ≤ radius x := hx.1
  have hu : radius x ≤ 3*t.val/8 := hx.2
  have hc : 0 < clearance r := div_pos (sub_pos.mpr hr') (by norm_num)
  constructor
  · linarith only [hl,mul_pos hc t.property]
  · linarith only [hu,mul_lt_mul_of_pos_right hr t.property]

private theorem relocate (t : Spacing) (hn : 0 < n) (hm : 0 < m)
    (hl : t.val * n < (m:ℝ)+1) (hu : (m:ℝ) ≤ t.val * n)
    (hr : 3/16 < r) (hc : 0 < clearance r)
    (hs : (r+clearance r)/(clearance r/2) ≤ t.val * n) :
    location (reciprocal m hm) ⁻¹' Bond.Single.Collar.compact r ⊆
      location (reciprocal n hn) ⁻¹' band t r := by
  intro x hx
  have hw := hx.1.1
  have hv := hx.2
  change r + clearance r ≤ radius (fun i => (reciprocal m hm).val * (x i : ℝ)) at hw
  change radius (fun i => (reciprocal m hm).val * (x i : ℝ)) ≤ 3/8 at hv
  rw [radius_sample,le_div_iff₀ (Nat.cast_pos.mpr hm)] at hw
  rw [radius_sample,div_le_iff₀ (Nat.cast_pos.mpr hm)] at hv
  change (r+clearance r/2)*t.val ≤ radius (fun i => (reciprocal n hn).val * (x i : ℝ)) ∧
    radius (fun i => (reciprocal n hn).val * (x i : ℝ)) ≤ 3*t.val/8
  rw [radius_sample,le_div_iff₀ (Nat.cast_pos.mpr hn),div_le_iff₀ (Nat.cast_pos.mpr hn)]
  constructor
  · have hp : 0 < r + clearance r := by linarith only [hr,hc]
    linarith only [hw,(div_le_iff₀ (half_pos hc)).mp hs,mul_lt_mul_of_pos_left hl hp]
  · linarith only [hu,hv]

theorem panel (hν : IsFreeBoundaryState betaChi ν) (t : Spacing)
    (hr : 3/16 < r) (hr' : r < 1/4) (hd : 0 < d) :
    ∃ U : Set (Point 2), IsCompact U ∧ U ⊆ shell (4*(r*t.val)) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location (reciprocal n hn) ⁻¹' U ∧
        (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
        Competes ν ⌊t.val*(n:ℝ)⌋₊ (reciprocal n hn) d Y := by
  obtain ⟨M,hM,hp⟩ := Bond.Single.Collar.panel hν hr hr' hd
  obtain ⟨K,hK⟩ := exists_nat_gt (2/t.val)
  refine ⟨band t r,band_compact t r,band_subset t hr hr',
    M * Fit.factor K,mul_pos hM (Fit.factor_pos K),?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop t.property
  have hs := tendsto_nat_floor_atTop.comp ht
  have hc : 0 < clearance r := div_pos (sub_pos.mpr hr') (by norm_num)
  filter_upwards [hs.eventually hp,hs.eventually_gt_atTop 0,
    ht.eventually_ge_atTop ((r+clearance r)/(clearance r/2))] with n hp' hm hsize hn
  let m := ⌊t.val*(n:ℝ)⌋₊
  have hl : t.val * n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (m:ℝ) ≤ t.val * n := Nat.floor_le (mul_nonneg t.property.le (Nat.cast_nonneg _))
  have hk : n ≤ K*m := by
    have hk' : 2 < (K:ℝ)*t.val := (div_lt_iff₀ t.property).mp hK
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    have hv : (n:ℝ) ≤ K*m := by
      linarith only [mul_lt_mul_of_pos_right hk' (Nat.cast_pos.mpr hn),
        mul_le_mul_of_nonneg_left (show t.val*n ≤ 2*m by linarith only [hl,hm'])
          (Nat.cast_nonneg K)]
    exact_mod_cast hv
  obtain ⟨Y,hy,hw,hy'⟩ := hp' hm
  obtain ⟨P,he,hP,hP'⟩ := Bond.Single.Barrier.Compact.Scaled.adjusted hν hn hm hk hw hy'
  exact ⟨P,he.symm ▸ (hy.trans (relocate t hn hm hl hu hr hc hsize)),hP,hP'⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
