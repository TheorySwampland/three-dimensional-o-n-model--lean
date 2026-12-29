module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Panel

/-! At a fixed physical scale the collar is rounded on a second mesh. Its support stays strictly inside the target shell and the rescaled noise has uniformly bounded precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Scaled

open StatisticalMechanics NonGaussian MeasureTheory Critical Filter Critical.Interaction
open Equator.Window
open Stress.Fixed Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord)
open Planar.Recovery (location)
open Planar.Recovery.Block

open QFTInfra.Foundation (Point)
open Threshold (boxSum_pos boxSum_mono)

variable {ν : Bond.State} {d : ℝ} {m n : ℕ}

private def band (t : Spacing) : Set (Point 2) :=
  {x | (7/32+1/256)*t.val ≤ radius x ∧ radius x ≤ 3*t.val/8}

private theorem band_compact (t : Spacing) : IsCompact (band t) := by
  have hc : IsClosed (band t) :=
    (isClosed_le continuous_const Collision.radius_continuous).inter
      (isClosed_le Collision.radius_continuous continuous_const)
  refine (isCompact_closedBall (0 : Point 2) (3*t.val/8)).of_isClosed_subset hc fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Collision.norm_le_radius x).trans hx.2

private theorem band_subset (t : Spacing) : band t ⊆ Single.shell (4*(7*t.val/32)) := by
  intro x hx
  have hl : (7/32+1/256)*t.val ≤ radius x := hx.1
  have hu : radius x ≤ 3*t.val/8 := hx.2
  have ht : 0 < t.val := t.property
  constructor <;> linarith only [hl,hu,ht]

private theorem relocate (t : Spacing) (hn : 0 < n) (hm : 0 < m)
    (hl : t.val * n < (m:ℝ)+1) (hu : (m:ℝ) ≤ t.val * n) (hs : 58 ≤ t.val * n) :
    location (reciprocal m hm) ⁻¹' Collar.compact (7/32) ⊆
      location (reciprocal n hn) ⁻¹' band t := by
  intro x hx
  have hw := hx.1.1
  have hv := hx.2
  change 7/32 + clearance (7/32) ≤ radius (fun i => (reciprocal m hm).val * (x i : ℝ)) at hw
  change radius (fun i => (reciprocal m hm).val * (x i : ℝ)) ≤ 3/8 at hv
  rw [radius_sample,le_div_iff₀ (Nat.cast_pos.mpr hm),clearance] at hw
  rw [radius_sample,div_le_iff₀ (Nat.cast_pos.mpr hm)] at hv
  change (7/32+1/256)*t.val ≤ radius (fun i => (reciprocal n hn).val * (x i : ℝ)) ∧
    radius (fun i => (reciprocal n hn).val * (x i : ℝ)) ≤ 3*t.val/8
  rw [radius_sample,le_div_iff₀ (Nat.cast_pos.mpr hn),div_le_iff₀ (Nat.cast_pos.mpr hn)]
  constructor <;> linarith only [hl,hu,hs,hw,hv]

private theorem adjusted (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (hm : 0 < m)
    {K : ℕ} (hk : n ≤ K*m) {M : ℝ} {Y : Ramp.Panel}
    (hy : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M)
    (hc : Barrier.Competes ν m (reciprocal m hm) d Y) :
    ∃ P : Ramp.Panel, P.support = Y.support ∧
      (∀ x ∈ P.support, P.weight x ∈ Set.Icc 0 (M*Fit.factor K)) ∧
      Barrier.Competes ν m (reciprocal n hn) d P := by
  let X := Recovery.Panel.mass ν (reciprocal m hm)
  let Z := Recovery.Panel.mass ν (reciprocal n hn)
  have hp : 0 < X := boxSum_pos hν _
  have hz : 0 < Z := boxSum_pos hν _
  have ha : Recovery.Layer.radius (reciprocal n hn) ≤ K*m := by
    simpa only [Recovery.Layer.radius,reciprocal,inv_inv,Nat.ceil_natCast] using hk
  have hs : boxSum ν m ≤ X := by
    apply boxSum_mono hν
    simp only [Recovery.Panel.radius,reciprocal,inv_inv,Nat.ceil_natCast]
    omega
  have hf := (Fit.mass_le hν hm ha).trans
    (mul_le_mul_of_nonneg_left hs (Fit.factor_pos K).le)
  have hY : Y.Fits Y.support M := ⟨Finset.Subset.refl _,hy⟩
  refine ⟨Recovery.Layer.rescale X Z Y,rfl,(Recovery.Layer.rescale_fits hY hp hz hf).2,?_⟩
  intro G hg hi
  obtain ⟨g,hg',he⟩ := hc G hg hi
  let objective (v : SpinConfiguration 2 → Report.Gaussian.Table (Coord Y)) : Prop :=
    let z := fun σ => Report.Gaussian.smooth g (v σ)
    copyPair ν (width 1 m) G G ≤
      2 * (∫ σ, G σ * z σ ∂ν.toMeasure) - (∫ σ, z σ * z σ ∂ν.toMeasure) + d
  exact ⟨g,hg',(congrArg objective (Barrier.rescale hz X Y)).mpr he⟩

theorem panel (hν : IsFreeBoundaryState betaChi ν) (t : Spacing) (hd : 0 < d) :
    ∃ U : Set (Point 2), IsCompact U ∧ U ⊆ Single.shell (4*(7*t.val/32)) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location (reciprocal n hn) ⁻¹' U ∧
        (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
        Barrier.Competes ν ⌊t.val*(n:ℝ)⌋₊ (reciprocal n hn) d Y := by
  obtain ⟨M,hM,hp⟩ := Collar.panel hν (r := 7/32) (by norm_num) (by norm_num) hd
  obtain ⟨K,hK⟩ := exists_nat_gt (2/t.val)
  refine ⟨band t,band_compact t,band_subset t,M * Fit.factor K,mul_pos hM (Fit.factor_pos K),?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop t.property
  have hs := tendsto_nat_floor_atTop.comp ht
  filter_upwards [hs.eventually hp,hs.eventually_gt_atTop 0,ht.eventually_ge_atTop 58]
    with n hp' hm h58 hn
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
  obtain ⟨Y,hy,hw,hc⟩ := hp' hm
  obtain ⟨P,he,hP,hP'⟩ := adjusted hν hn hm hk hw hc
  exact ⟨P,he.symm ▸ (hy.trans (relocate t hn hm hl hu h58)),hP,hP'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Scaled
end
