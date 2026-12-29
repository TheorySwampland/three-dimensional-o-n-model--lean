module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Gain

/-! A nonstationary cluster forces a signal in a bounded time window
on every sequence realizing that cluster. Both the height and the
width can be chosen before the realizing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set
open Speed (spacing error exponential)
open scoped Topology

variable {b : ℝ → ℝ} {ρ β t₀ K : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2}

private theorem signal_window (hr : 0 < ρ) (hb : ∀ s ≥ t₀, 0 ≤ b s)
    (hK : ∀ s ≥ t₀, b s ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ R > (0:ℝ), ∀ t, ε < exponential b t₀ ρ t →
      ∃ s ≥ t₀, |s-t| < R ∧ ε < b s := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hr)).mul_const K
  rw [zero_mul] at ht
  obtain ⟨R,hR,htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨R,hR,fun t h => ?_⟩
  by_contra! hn
  refine h.not_ge (ciSup_le fun s => ?_)
  rcases lt_or_ge |(s:ℝ)-t| R with hs | hs
  · exact (mul_le_of_le_one_left (hb _ s.property) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _)))).trans
      (hn _ s.property hs)
  · refine (mul_le_mul ?_ (hK _ s.property) (hb _ s.property) (Real.exp_pos _).le).trans htail.le
    rw [Real.exp_le_exp,neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hs hr.le)

/-- A separated magnetic test with nonzero response forces a uniform
positive reading before or after each sufficiently late visit. -/
theorem window_of_nonstationary (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hr : 0 < ρ) (hβ : 0 < β) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hK : ∀ s ≥ t₀, b s ≤ K)
    (hv : ∀ i : Separate.Test, Speed.Bound (exponential b t₀ ρ) β
      (measurement ν S p i ∘ spacing)) (hn : ¬Scales Q (-rate Q p)) :
    ∃ ε > (0:ℝ), ∃ R > (0:ℝ), ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q) →
        ∀ᶠ j in atTop, ∃ s ≥ t₀, |s-t j| < R ∧ ε < b s := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (scales_of_response_zero hν hS hp hQ) hn)
  obtain ⟨C,hC,hbnd⟩ := hv i
  let L := |response i p Q|
  have hL : 0 < L := abs_pos.mpr hi
  let ε := L / (4*(C+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR,hwin⟩ := signal_window hr hb hK he
  refine ⟨ε,he,R,hR,fun t ht hy => ?_⟩
  have hs := (tendsto_deriv_read hν hS hp ht hy i).abs
  have he' : Tendsto (error β) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hβ)
  filter_upwards [ht.eventually hbnd,ht.eventually (he'.eventually (gt_mem_nhds he)),
    hs.eventually (lt_mem_nhds (half_lt_self hL))] with j hB he₀ hj
  apply hwin
  by_contra! hle
  have hm := hB.2.trans (mul_le_mul_of_nonneg_left (add_le_add hle he₀.le) hC)
  have hx : ε * (4*(C+1)) = L := div_mul_cancel₀ _ (by positivity)
  change L / 2 < |deriv (measurement ν S p i ∘ spacing) (t j)| at hj
  linarith only [hj,hm,hx,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
