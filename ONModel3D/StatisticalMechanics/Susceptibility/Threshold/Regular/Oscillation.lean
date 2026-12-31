module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Compact
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Path
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Patch

/-! The oscillation of a lattice table near a fixed, separated configuration.
The error in rounding is counted at both ends of every displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Filter Direction
open PhaseDiagram.Decay.Tensor (point corner norm_corner_le)
open scoped Topology

variable {n : ℕ} {R : ℕ → ℕ} {r C ε t : ℝ} {x y z : Point}

def readPair (R : ℕ → ℕ) (M : ℕ → PairTable) (i : ℕ) (p : Point × Point) : ℝ :=
  M i (corner (R i) p.1) (corner (R i) p.2)

def readTriple (R : ℕ → ℕ) (G : ℕ → TripleTable) (i : ℕ) (p : Point × Point × Point) : ℝ :=
  G i (corner (R i) p.1) (corner (R i) p.2.1) (corner (R i) p.2.2)

theorem close_corner (hn : 1 ≤ n) (x : Point) :
    dist (point n (corner n x)) x ≤ 2 / n := by rw [dist_eq_norm]; exact norm_corner_le hn x

theorem corner_limit (hR : Tendsto R atTop atTop) (x : Point) :
    Tendsto (fun i => point (R i) (corner (R i) x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((hR.eventually_ge_atTop 1).mono fun _ hi => close_corner hi _)
    ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp hR)

private theorem margin (hr : 0 < r) (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ t > (0:ℝ), 5*t ≤ r ∧ 9*t*C < ε := by
  obtain ⟨δ,hδ,h⟩ := exists_pos_mul_lt he (9*C)
  refine ⟨min (r/5) δ, lt_min (by positivity) hδ,?_,?_⟩
  · linarith only [min_le_left (r/5) δ]
  · rw [mul_comm (9*C)] at h
    rw [mul_comm 9, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) h

private theorem near (hn : 1 ≤ n) (h : 2/(n:ℝ) ≤ t/4)
    (hr : 5*t ≤ r) (hx : dist y x < t/2) :
    dist (point n (corner n x)) x ≤ r ∧ dist (point n (corner n y)) x ≤ r ∧
    dist (point n (corner n y)) (point n (corner n x)) ≤ t ∧
    ∀ w : Site, dist (point n w) (point n (corner n x)) ≤ 2*t → dist (point n w) x ≤ r := by
  have ht := dist_nonneg.trans hx.le
  have ha := (close_corner hn x).trans h
  have hb := (close_corner hn y).trans h
  have hc := dist_triangle (point n (corner n y)) y x
  refine ⟨by linarith only [hr,ht,ha], by linarith only [hr,ht,hx,hb,hc], ?_, ?_⟩
  · rw [dist_comm _ x] at ha
    linarith only [dist_triangle (point n (corner n y)) x (point n (corner n x)), ha,hb,hc,hx]
  · intro w hw
    linarith only [dist_triangle (point n w) (point n (corner n x)) x, hr,ht,ha,hw]

theorem PairPatch.local_bound {M : ℕ → PairTable} (hp : PairPatch R M x z)
    (hR : Tendsto R atTop atTop) : Local (readPair R M) (x,z) := by
  obtain ⟨r,C,hr,hC,he⟩ := hp
  refine ⟨⟨C,hC,?_⟩,?_⟩
  · filter_upwards [he, Metric.tendsto_nhds.mp (corner_limit hR x) _ hr,
      Metric.tendsto_nhds.mp (corner_limit hR z) _ hr] with i hi hx hz
    exact (hi _ _ hx.le hz.le).value
  intro ε hε
  obtain ⟨t,ht,htr,he'⟩ := margin hr hC hε
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [he,hR.eventually_ge_atTop 1,
    ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp hR).eventually_lt_const
      (show 0 < t/4 by positivity)] with i hi hn h p hp
  rw [Prod.dist_eq,max_lt_iff] at hp
  obtain ⟨hx,_,hd,hx'⟩ := near hn h.le htr hp.1
  obtain ⟨_,hz,hv,hz'⟩ := near hn h.le htr hp.2
  have hm := vary hn (fun u => M i u (corner (R i) p.2)) hC hd
    (fun w hw => (hi _ _ (hx' w hw) hz).first)
  have hl := vary hn (M i (corner (R i) x)) hC hv
    (fun w hw => (hi _ _ hx (hz' w hw)).second)
  rw [Real.dist_eq]
  refine (abs_sub_le _ _ _).trans_lt ((add_le_add hm hl).trans_lt ?_)
  linarith only [he',mul_nonneg ht.le hC]

theorem TriplePatch.local_bound {G : ℕ → TripleTable} (hp : TriplePatch R G y x z)
    (hR : Tendsto R atTop atTop) : Local (readTriple R G) (y,x,z) := by
  obtain ⟨r,C,hr,hC,he⟩ := hp
  refine ⟨⟨C,hC,?_⟩,?_⟩
  · filter_upwards [he, Metric.tendsto_nhds.mp (corner_limit hR y) _ hr,
      Metric.tendsto_nhds.mp (corner_limit hR x) _ hr,
      Metric.tendsto_nhds.mp (corner_limit hR z) _ hr] with i hi hy hx hz
    exact (hi _ _ _ hy.le hx.le hz.le).value
  intro ε hε
  obtain ⟨t,ht,htr,he'⟩ := margin hr hC hε
  refine ⟨t/2,half_pos ht,?_⟩
  filter_upwards [he,hR.eventually_ge_atTop 1,
    ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp hR).eventually_lt_const
      (show 0 < t/4 by positivity)] with i hi hn h p hp
  simp only [Prod.dist_eq,max_lt_iff] at hp
  obtain ⟨hy,_,ha,hy'⟩ := near hn h.le htr hp.1
  obtain ⟨hx,hx₂,hd,hx'⟩ := near hn h.le htr hp.2.1
  obtain ⟨_,hz,hv,hz'⟩ := near hn h.le htr hp.2.2
  have hf := vary hn (fun u => G i u (corner (R i) p.2.1) (corner (R i) p.2.2)) hC ha
    (fun w hw => (hi _ _ _ (hy' w hw) hx₂ hz).insertion)
  have hm := vary hn (fun u => G i (corner (R i) y) u (corner (R i) p.2.2)) hC hd
    (fun w hw => (hi _ _ _ hy (hx' w hw) hz).first)
  have hl := vary hn (G i (corner (R i) y) (corner (R i) x)) hC hv
    (fun w hw => (hi _ _ _ hy hx (hz' w hw)).second)
  rw [Real.dist_eq]
  refine (abs_sub_le _ _ _).trans_lt
    ((add_le_add hf ((abs_sub_le _ _ _).trans (add_le_add hm hl))).trans_lt ?_)
  linarith only [he']

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
end
