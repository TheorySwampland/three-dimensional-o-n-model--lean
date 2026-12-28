module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mean

/-! A critical wall statistic that already separates the two source
experiments before any magnetic scaling limit. Its errors cost only
the unheated means of the two legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped Topology ENNReal

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Pair} {d A t : ℝ}

theorem far_mean (h : SourceBounds l N P d A) (ht : Current.BoundedTwist) (hd : 0 < d)
    (hn : Tendsto N l atTop) :
    Tendsto (fun i => ∫ σ, (P i).Y σ ∂vacuum) l (𝓝 0) := by
  obtain ⟨C,hC,hcut⟩ := Delete.Source.joint ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs : Tendsto (fun s : ℝ => C * (A * s^d)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun s : ℝ => s^d) (𝓝[>] 0) (𝓝 0) := by
      have he := (Real.continuous_rpow_const hd.le).continuousWithinAt
        (s := Set.Ioi (0:ℝ)) (x := 0)
      simpa only [ContinuousWithinAt, Real.zero_rpow hd.ne'] using he
    simpa only [mul_zero] using (hp.const_mul A).const_mul C
  obtain ⟨s,hs',hsmall⟩ := (eventually_mem_nhdsWithin.and (hs.eventually_lt_const hε)).exists
  have hpos : 0 < s := hs'
  let r : ℕ → ℕ := fun n => ⌊s * (n:ℝ)⌋₊
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hpos.le).comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto r atTop atTop := tendsto_nat_floor_mul_atTop _ hpos
  filter_upwards [h.test r s hpos hr,(hr'.comp hn).eventually (eventually_ge_atTop 4)]
    with i hi hic
  have hu := hcut hic 1 (P i).Y (fun _ _ _ => rfl) hi.2.1 (fun _ => zero_le_one)
    (P i).far_nonneg
  have one : (∫ _ : SpinConfiguration 2, (1 : ℝ) ∂Delete.Source.free (r (N i))) = 1 := by
    simp [Delete.Source.free]
  simp only [Function.comp_apply, ContinuousMap.one_apply, one_mul, one, mul_one] at hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (P i).far_nonneg)]
  exact hu.trans_lt ((mul_le_mul_of_nonneg_left hi.2.2.2 hC.le).trans_lt hsmall)

/-- Clipping the real conditional mean avoids discontinuous thresholds
even at an individual lattice spacing. -/
def gate (r : ℕ) (q : Pair) : Observable :=
  ⟨fun σ => min 1 (predict (box r) q.X σ),continuous_const.min (predict (box r) q.X).continuous⟩

theorem gate_pos (r : ℕ) (q : Pair) (σ : SpinConfiguration 2) :
    0 ≤ gate r q σ := by
  apply le_min zero_le_one
  change 0 ≤ resample betaChi (box r) q.X σ
  rw [← integral_updateLaw]
  exact integral_nonneg q.near_nonneg

theorem gate_le (r : ℕ) (q : Pair) (σ : SpinConfiguration 2) :
    gate r q σ ≤ 1 := min_le_left ..

theorem gate_local {r : ℕ} {q : Pair} (hx : DependsOn q.X (box (r/2) : Set Site)) :
    DependsOn (gate r q) (rim (box r) : Set Site) := by
  have h := predict_depends (hx.mono (Finset.coe_subset.mpr
    (Critical.Cut.box_subset (Nat.div_le_self r 2))))
  exact fun _ _ he => congrArg (min (1:ℝ)) (h he)

theorem gate_vacuum (r : ℕ) (q : Pair) :
    (∫ σ, gate r q σ ∂vacuum) ≤ ∫ σ, q.X σ ∂vacuum := by
  have he := Wall.pull (A := box r) q.X (H := fun _ => 1)
    measurable_const (fun _ _ _ => rfl) (integrable_const _)
  simp only [mul_one] at he
  rw [he]
  exact integral_mono (Wall.integrable _) (Wall.integrable _) fun _ => min_le_right ..

theorem gate_source {r : ℕ} {q : Pair} (hr : 4 ≤ r)
    (hx : DependsOn q.X (box (r/2) : Set Site)) (hy : DependsOn q.Y (Delete.Source.far r)) :
    (∫ σ, 1 - gate r q σ ∂(fieldMeasure q).toMeasure) ≤ ∫ σ, q.Y σ ∂vacuum := by
  let H : Observable := q.Y * (1 - gate r q)
  have hd : DependsOn H (box r : Set Site)ᶜ := by
    intro σ τ he
    have he' := gate_local hx (fun x hx => he x (Finset.mem_sdiff.mp hx).2)
    have he'' := hy (fun x h => he x (Delete.Source.outside hr h))
    simp only [H, ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      ContinuousMap.one_apply,he',he'']
  change (∫ σ, 1 - gate r q σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal (q.source σ))) ≤ _
  rw [integral_withDensity_eq_integral_toReal_smul q.source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hsource (σ : SpinConfiguration 2) :
      (ENNReal.ofReal (q.source σ)).toReal = q.source σ :=
    ENNReal.toReal_ofReal (q.source_nonneg σ)
  simp only [hsource,smul_eq_mul]
  simp only [Pair.source,mul_assoc]
  change (∫ σ, q.X σ * H σ ∂vacuum) ≤ _
  rw [Wall.pull q.X H.continuous.measurable hd (Wall.integrable H)]
  refine integral_mono (Wall.integrable (predict (box r) q.X * H)) (Wall.integrable q.Y)
    fun σ => ?_
  let z := predict (box r) q.X σ
  change z * (q.Y σ * (1 - min 1 z)) ≤ q.Y σ
  rw [mul_left_comm]
  refine mul_le_of_le_one_right (q.far_nonneg _) ?_
  rcases le_total 1 z with h | h
  · simp [min_eq_left h]
  rw [min_eq_right h]
  nlinarith [sq_nonneg z]

theorem gate_limit (h : SourceBounds l N P d A) (hw : Current.BoundedTwist) (hd : 0 < d)
    (hn : Tendsto N l atTop) (ht : 0 < t) :
    Tendsto (fun i => (∫ σ, gate ⌊t * N i⌋₊ (P i) σ ∂vacuum) +
      ∫ σ, 1 - gate ⌊t * N i⌋₊ (P i) σ ∂(fieldMeasure (P i)).toMeasure) l (𝓝 0) := by
  have hz := (h.mean hw hd hn).add (far_mean h hw hd hn)
  rw [add_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun i => ?_) ?_
  · exact add_nonneg (integral_nonneg (gate_pos _ _))
      (integral_nonneg fun σ => sub_nonneg.mpr (gate_le ..))
  let r : ℕ → ℕ := fun n => ⌊t * (n:ℝ)⌋₊
  have hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto r atTop atTop := tendsto_nat_floor_mul_atTop _ ht
  filter_upwards [h.test r t ht hr,(hr'.comp hn).eventually (eventually_ge_atTop 4)]
    with i hi hic
  exact add_le_add (gate_vacuum ..) (gate_source hic hi.1 hi.2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
