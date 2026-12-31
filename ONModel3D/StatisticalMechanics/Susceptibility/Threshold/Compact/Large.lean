module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Radial

/-! Readers at radii larger than the reference radius. A test outside
such a sphere also tests the unit sphere, so one application of the
inner cube comparison suffices at every larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (unit Positive)
open Bond (State Observable width Magnetic probe)
open Bond.Single (action_probe)
open Uniqueness Uniqueness.Rank.Radial.Wall
open Read (back back_pair cylinder_probe resized_cylinder cube_contract represent space)
open Read.Word.Variable (Origin innerWall innerWall_norm Reader)
open Equator.Law (dimension)
open Equator.Rigid.Special (primaryLaws)
open Equator.Rigid.Special.Radial (primary_system)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {ρ M Δ : ℝ}

private theorem cube_le {s : Spacing} (hs : 1 ≤ s.val) (v : Magnetic Q) :
    ‖restrict (Dual.cube unit) v‖ ≤ ‖restrict (Dual.cube s) v‖ := by
  have hsub : Dual.cube unit ⊆ Dual.cube s :=
    Metric.ball_subset_ball (by change (1:ℝ)/8/2 ≤ s.val/8/2; linarith only [hs])
  have hm := restrict_measurable (Dual.cube unit) v
  let z := restrict (Dual.cube unit) v
  have he : ⟪z,restrict (Dual.cube s) v⟫_ℝ = ‖z‖^2 := by
    rw [Dual.right (hm.mono (info_mono hsub)),← Dual.right hm,real_inner_self_eq_norm_sq]
  rcases (norm_nonneg z).eq_or_lt with h|h
  · exact h.ge.trans (norm_nonneg _)
  apply le_of_mul_le_mul_left _ h
  rw [← sq,← he]
  exact real_inner_le_norm ..

theorem large_inside (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (ha : Input ν p u r X ρ M) {s : Spacing} (hs : 1 ≤ s.val)
    {w : Magnetic Q} (hw : Origin ν hS f h.pos p s X w) :
    AEStronglyMeasurable[info interior] (back sc s w) Q.toMeasure := by
  obtain ⟨v,_,hv⟩ := ha.origin hS h hk (s := unit) le_rfl
  let B := M*(unit.val/8)^(-ρ)
  refine Dual.shared (s := unit) (B := B) hν hS hf h sc
    (restrict_measurable _ _) le_rfl fun y hy => ?_
  have hc : Continuous (fun z : Magnetic Q => restrict (Dual.cube unit) z) :=
    continuous_subtypeVal.comp (condExpL2 ℝ ℝ (info_le (Dual.cube unit))).continuous
  refine Read.exterior_induction (m := fun z =>
    |⟪back sc s w,z⟫_ℝ| ≤ B * ‖restrict (Dual.cube unit) z‖) hy
    (isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul hc.norm))
    fun F hF => ?_
  obtain ⟨hr,ho⟩ := resized_cylinder hF Δ s
  have hl := Bond.Single.Outer.outside
    (div_le_div_of_nonneg_right (show unit.val ≤ s.val from hs) (by norm_num : (0:ℝ) ≤ 4)) ho
  rw [back_pair sc s w (cylinder_probe hF Q),action_probe,
    tendsto_nhds_unique (hw.pair hν ho) (hv.pair hν hl)]
  exact (ha.cube hν hS hf h hk hv le_rfl hr).trans
    (mul_le_mul_of_nonneg_left ((cube_le hs _).trans (cube_contract sc s F))
      (mul_nonneg ha.positive.le (Real.rpow_nonneg (div_nonneg unit.property.le (by norm_num)) _)))

theorem reader_large (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (sc : Scales Q (dimension f Q))
    (ha : Input ν p u r X ρ M) (s : Spacing) (hs : 1 ≤ s.val) :
    ∃ x : space Q (dimension f Q), Reader ν hS f h.pos p sc s X x := by
  let B := M * (unit.val/8)^(-ρ)
  have hb : 0 ≤ B :=
    mul_nonneg ha.positive.le (Real.rpow_nonneg (div_nonneg unit.property.le (by norm_num)) _)
  have hw : ∀ᶠ i in p, ‖innerWall ν s (u i) (X i)‖ ≤ B := by
    filter_upwards [ha.norm_pos,ha.wall_bound (s := unit) le_rfl] with i hi hj
    rw [innerWall_norm _ hi] at hj ⊢
    exact (div_le_div_of_nonneg_right
      (Read.Word.Variable.Sharp.antitone hν _
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (show unit.val ≤ s.val from hs) (by norm_num))
          (Nat.cast_nonneg _)) (by norm_num))) hi.le).trans hj
  obtain ⟨w,_,ho⟩ := Bond.Single.Barrier.Compact.weak hS h.limit.1 hk hb hw
  have hi := large_inside hν hS hf h hk sc ha hs ho
  have sys := primary_system hν hS hf hQ
  have hp : Positive Q (dimension f Q) :=
    Planar.Recovery.Layer.Match.Sphere.positive hν hS hf h.cluster sys.covariance
  obtain ⟨V,hV,hV'⟩ := represent sys.positive sys.regular sys.moments sys.covariance hp
    sys.geometry hi (restrict_measurable _ _)
  exact ⟨V,w,ho,fun _ => hV,hV'⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
