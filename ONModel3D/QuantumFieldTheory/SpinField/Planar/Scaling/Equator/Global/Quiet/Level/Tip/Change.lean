module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Packing
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import UniqueCFT.Entropy.Pulse.Platform

/-! The distribution needed for packing follows from coverage by a
Lipschitz change of parameters. One uses a single radius in the interior
and the two radii of tangent arcs in the exterior estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open MeasureTheory Set
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal NNReal MeasureTheory

variable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {K : ℝ≥0} {g : α → α} {S T : Set α} {c : ℝ≥0∞}

theorem image_cover (hs : MeasurableSet S) (hg : AEMeasurable g (μ.restrict S))
    (ht : T ⊆ g '' S) (h : ∀ A ⊆ S, μ (g '' A) ≤ c * μ A) :
    μ.restrict T ≤ c • (μ.restrict S).map g := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.restrict_apply hA,smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable hg hA,Measure.restrict_apply' hs]
  refine (measure_mono ?_).trans (h (g ⁻¹' A ∩ S) inter_subset_right)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := ht hy.2
  exact ⟨z,⟨hy.1,hz⟩,rfl⟩

theorem length_cover {I J : Set ℝ} {u : ℝ → ℝ}
    (hi : MeasurableSet I) (hu : LipschitzOnWith K u I) (hj : J ⊆ u '' I) :
    volume.restrict J ≤ (K:ℝ≥0∞) • (volume.restrict I).map u := by
  refine image_cover hi (hu.continuousOn.aemeasurable hi) hj fun A hA => ?_
  simpa only [hausdorffMeasure_real,ENNReal.rpow_one] using
    (hu.mono hA).hausdorffMeasure_image_le (d := 1) zero_le_one

theorem area_cover {I J : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ × ℝ}
    (hi : MeasurableSet I) (hu : LipschitzOnWith K u I) (hj : J ⊆ u '' I) :
    volume.restrict J ≤ (K:ℝ≥0∞)^2 • (volume.restrict I).map u := by
  refine image_cover hi (hu.continuousOn.aemeasurable hi) hj fun A hA => ?_
  simpa only [hausdorffMeasure_prod_real,ENNReal.rpow_two] using
    (hu.mono hA).hausdorffMeasure_image_le (d := 2) zero_le_two

variable [MetricSpace α] [BorelSpace α] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {n : ℕ} {d : ℝ} {f : α → ℝ≥0∞} {u : ℕ → α → α}
    {P : α → ℕ → VonNeumannAlgebra H} {Y : α → VonNeumannAlgebra H}

theorem pack_on (v : Vacuum ξ) (hs : MeasurableSet S) (hd : 0 ≤ d) (hn : 1 ≤ d * n)
    (hg : ∀ j < n, ContinuousOn (u j) S)
    (hc : ∀ j < n, μ.restrict T ≤ c • (μ.restrict S).map (u j))
    (h : ∀ z ∈ S, Apart (P z n) (Y z) ∧ Approximable (Y z) ∧
      ∀ j < n, P z j ≤ P z (j+1) ∧ f (u j z) ≤ chargeAt ξ (P z j) (P z (j+1)) (Y z)) :
    (∫⁻ z in T, f z ∂μ) ≤ ENNReal.ofReal d *
      (c * ∫⁻ z in S, chargeAt ξ (P z 0) (P z n) (Y z) ∂μ) :=
  per_step hd hn (pack v (fun j hj => (hg j hj).aemeasurable hs) hc
    ((ae_restrict_mem hs).mono h))

theorem time_steps {l : ℝ} (hd : 0 < d) (hl : d ≤ l/2) :
    ∃ n : ℕ, n*d ≤ l ∧ 1 ≤ (2*d/l) * n := by
  have hp : 0 < l := by linarith only [hd,hl]
  have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (l/d))
  refine ⟨⌊l/d⌋₊,(le_div_iff₀ hd).mp (Nat.floor_le (by positivity)),?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [h,hl]

/-- Pack increments of duration d in a flow lasting l. The endpoint
charge is for the full flow, independent of d. -/
theorem pack_time {l : ℝ} {U : ℝ → α → α} {A : α → ℝ → VonNeumannAlgebra H}
    (v : Vacuum ξ) (hs : MeasurableSet S) (hd : 0 < d) (hl : d ≤ l/2)
    (hg : ∀ t ∈ Icc 0 (l-d), ContinuousOn (U t) S)
    (hc : ∀ t ∈ Icc 0 (l-d), μ.restrict T ≤ c • (μ.restrict S).map (U t))
    (h : ∀ z ∈ S, MonotoneOn (A z) (Icc 0 l) ∧ Apart (A z l) (Y z) ∧ Approximable (Y z) ∧
      ∀ t ∈ Icc 0 (l-d), f (U t z) ≤ chargeAt ξ (A z t) (A z (t+d)) (Y z)) :
    (∫⁻ z in T, f z ∂μ) ≤ ENNReal.ofReal (2*d/l) *
      (c * ∫⁻ z in S, chargeAt ξ (A z 0) (A z l) (Y z) ∂μ) := by
  obtain ⟨m,hm,hm'⟩ := time_steps hd hl
  have hp : 0 < l := by linarith only [hd,hl]
  have ht (j : ℕ) (hj : j ≤ m) : (j:ℝ)*d ∈ Icc 0 l :=
    ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd.le).trans hm⟩
  have ht' (j : ℕ) (hj : j < m) : (j:ℝ)*d ∈ Icc 0 (l-d) := by
    refine ⟨(ht _ hj.le).1,le_sub_iff_add_le.mpr ?_⟩
    simpa only [Nat.cast_succ,add_mul,one_mul] using (ht (j+1) hj).2
  refine le_trans (pack_on (P := fun z j => A z (j*d)) (Y := Y)
    (u := fun j => U (j*d)) v hs (by positivity) hm' (fun j hj => hg _ (ht' j hj))
      (fun j hj => hc _ (ht' j hj)) ?_) ?_
  · intro z hz
    obtain ⟨ha,ha',hy,hf⟩ := h z hz
    have hk := ha (ht m le_rfl) ⟨hp.le,le_rfl⟩ hm
    refine ⟨ha'.mono hk le_rfl,hy,fun j hj => ⟨ha (ht j hj.le) (ht (j+1) hj)
      (by rw [Nat.cast_succ,add_mul,one_mul]; exact le_add_of_nonneg_right hd.le),?_⟩⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hf _ (ht' j hj)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (setLIntegral_mono' hs fun z hz => ?_) bot_le) bot_le
  obtain ⟨ha,ha',-⟩ := h z hz
  rw [Nat.cast_zero,zero_mul]
  have hk := ha (ht m le_rfl) ⟨hp.le,le_rfl⟩ hm
  exact chargeAt_le_of_interval v.unit le_rfl hk (ha'.mono (ha ⟨le_rfl,hp.le⟩
    ⟨hp.le,le_rfl⟩ hp.le) le_rfl) ha'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
