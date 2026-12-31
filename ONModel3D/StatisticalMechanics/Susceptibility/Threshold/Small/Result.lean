module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Geometry
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Ratio
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Local

/-! Positivity of the ordinary magnetic limit and vanishing of the
relative remote response near the diagonal. The outer region, wall,
exponent and norm constant are all chosen before the separation. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open Filter Direction Determinant PhaseDiagram QuantumFieldTheory.SpinField
open NonGaussian (IsBoundaryPhase)
open NonGaussian.Threshold (free_boundary beta_pos twoPoint_pos axial_upper axial_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian.Threshold (axial boxDensity)
open Decay.Tensor (corner)
open Planar.Scaling.Thermal.Dose (arm)
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β] {F : ℕ → Frame} {R : ℕ → ℕ} {m l : Pair}

private theorem lower (G : Frame) (x z : Point) {r : ℕ} (hr : 1 ≤ r)
    (ha : G.a ^ 2 = axial (XY.freeState β) r) {c : ℝ} (hc : 0 < c)
    (h : c * boxDensity (XY.freeState β) r ≤
      spinTwoPoint (XY.freeState β) (G.site z - G.site x)) :
    c / pointDecayConstant ≤ G.m β x z := by
  have hν := free_boundary (β := β)
  have hp := pointDecayConstant_pos
  rw [magnetic (beta_pos (β := β)).le, ha, le_inv_mul_iff₀ (axial_pos hν r)]
  refine (mul_le_mul_of_nonneg_right (axial_upper hν hr) (div_pos hc hp).le).trans ?_
  rw [mul_div_assoc]
  refine le_trans (le_of_eq ?_) h
  rw [boxDensity]
  field_simp

private theorem fixed {M : ℕ → Pair} (hm : PairLimit M m) {x z : Point} (h : x ≠ z) :
    Tendsto (fun i => M i x z) atTop (𝓝 (m x z)) :=
  (hm x z h).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem positive (hd : Density β) (hs : Scale β F R)
    (hm : PairLimit (fun i => (F i).m β) m) : ∀ x z, x ≠ z → 0 < m x z := by
  intro x z hxz
  obtain ⟨T,hT⟩ := rounded_box x z
  obtain ⟨c,hc,h⟩ := hd T
  refine (div_pos hc pointDecayConstant_pos).trans_le (ge_of_tendsto (fixed hm hxz) ?_)
  filter_upwards [hs.grow.eventually_ge_atTop 1, hs.grow.eventually hT,
    hs.unit,hs.sites] with i hR hi ha hi'
  apply lower (F i) x z hR ha hc
  rw [hi']
  exact h (R i) hR _ hi

private theorem error {n : ℕ} (hn : 0 < n) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * (3 ^ n * δ)^((n:ℝ)⁻¹) < ε := by
  have hp : 0 < (n:ℝ)⁻¹ := by positivity
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat (3 ^ n : ℝ)).rpow_const
    (.inr hp.le)).const_mul C
  rw [Real.zero_rpow hp.ne',mul_zero] at ht
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hε)).exists
  have hk'' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨1/k,by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hk'' |>.trans
    (by norm_num),by simpa only [mul_one_div] using hk'⟩

private theorem frame {G : Frame} {x z : Point} {B J n r : ℕ} {Λ : Finset Site}
    {C D δ : ℝ} (hB : ‖z‖ + 4 ≤ B) (hJ : 1 ≤ J) (hr : J ≤ r)
    (ha : G.a ^ 2 = axial (XY.freeState β) r) (hs : G.site = corner r)
    (hn : 0 < n) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hΛ : Estimate β G r z B J n C D Λ)
    (hw : let A := Grid.interior r J z
          corner r x ∈ A ∧ corner r z ∈ A ∧
          arm β A (corner r x) * arm β A (corner r z) ≤
            δ * spinTwoPoint (XY.freeState β) (corner r z - corner r x)) :
    |G.l β x z / G.m β x z| ≤ C * (3 ^ n * δ)^((n:ℝ)⁻¹) := by
  have hν := free_boundary (β := β)
  have hA : G.a ^ 2 ≠ 0 := ha.trans_ne (axial_pos hν r).ne'
  have hg : 0 < spinTwoPoint (XY.freeState β) (G.site z - G.site x) :=
    twoPoint_pos hν (G.site z - G.site x)
  refine ratio_le (beta_pos (β := β)).le hA hΛ.exterior (Grid.interior_inside hB hJ hr)
    hΛ.contains ?_ ?_ hg hn hC hδ.le hδ' ?_ hΛ.remote
  · rw [hs]
    exact hw.1
  · rw [hs]
    exact hw.2.1
  · rw [hs]
    exact hw.2.2

theorem small (ha : Arm β) (hd : Density β) (hs : Scale β F R)
    (hc : ∀ y, Local β F R y) (hm : PairLimit (fun i => (F i).m β) m)
    (hl : PairLimit (fun i => (F i).l β) l) :
    ∀ z, Tendsto (fun x => l x z / m x z) (𝓝[≠] z) (𝓝 0) := by
  intro z
  obtain ⟨B,hB,hb⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (‖z‖+4)).and (hc z)).exists
  obtain ⟨J,hJ,n,C,D,hn,hC,he⟩ := ((eventually_ge_atTop 1).and hb).exists
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hδ',hε'⟩ := error hn C hε
  filter_upwards [self_mem_nhdsWithin, (ha.window hd hδ hJ z).filter_mono nhdsWithin_le_nhds]
    with x hx hw
  have hxz : x ≠ z := hx
  rw [Real.dist_eq,sub_zero]
  have ht := (fixed hl hxz).div (fixed hm hxz) (positive hd hs hm x z hxz).ne'
  refine lt_of_le_of_lt (le_of_tendsto ht.abs ?_) hε'
  filter_upwards [hs.grow.eventually_ge_atTop J, hs.grow.eventually hw,
    hs.unit,hs.sites,he] with i hR hi hu hv h
  obtain ⟨Λ,hΛ⟩ := h
  exact frame (x := x) hB hJ hR hu hv hn hC hδ hδ' hΛ hi

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
