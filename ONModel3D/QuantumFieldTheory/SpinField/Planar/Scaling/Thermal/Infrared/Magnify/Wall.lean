module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Bounded
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! Uniform positive-temperature cuts and the elementary geometry of
rounded dyadic walls. The smaller-wall price controls all larger free
and whole-lattice first moments, independently of their distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

structure Ready (R : Row) (C M : ℝ) : Prop where
  mesh : 3 ≤ R.n
  nonneg : 0 ≤ R.β
  pin : ∀ t, 0 < t → Pinning R.β t C
  estimate : Rewire.Estimate R.β M

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q : ℝ}
  {u : ℕ → ℕ} {Q P : FieldLaw 2} {R : Row} {C M r x : ℝ} {H : Dipole}

theorem ready (hB : Current.BoundedTwist) (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 < q) :
    ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ i in atTop, Ready (h.lattice hS i) C M := by
  obtain ⟨C,hC,hp⟩ := Stress.Fixed.Construction.WallGate.heatedPinning hB
  obtain ⟨M,hM,hm⟩ := Rewire.estimate hB
  refine ⟨C,hC,M,hM,?_⟩
  filter_upwards [h.strict.tendsto_atTop.eventually
    (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq),
    h.strict.tendsto_atTop.eventually_ge_atTop 3] with i hi hn
  exact ⟨hn,hi.1.le,hp _ hi.1.le hi.2.le,hm _ hi.1.le hi.2.le⟩

theorem radius_mul (R : Row) (m : ℕ) (hx : 0 ≤ x) :
    m * R.radius x ≤ R.radius (m*x) := by
  apply Nat.le_floor
  rw [Nat.cast_mul, mul_left_comm (R.n : ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx))
    (Nat.cast_nonneg _)

/-- A fixed gap of seven doublings leaves at least one unused layer
past the sixty-fourfold wall, even when both radii are rounded down. -/
theorem space (R : Row) (hx : 1 ≤ x) {k : ℕ} (hk : 7 ≤ k) :
    8*R.radius x < R.radius (64*x) ∧
    R.radius (64*x)+1 < R.radius (2^k*x) ∧
    8*R.radius x+2 < R.radius (2^k*x) := by
  have hx' := zero_le_one.trans hx
  have ht := R.radius_pos hx
  have hs : 64 * R.radius x ≤ R.radius (64*x) := by
    simpa using radius_mul R 64 hx'
  have hu : 2 * R.radius (64*x) ≤ R.radius (2^k*x) := by
    refine le_trans (radius_mul R 2 (mul_nonneg (by norm_num) hx')) (R.radius_mono ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hx'
    have := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) hk
    norm_num at this ⊢
    exact this
  omega

theorem Ready.free (h : Ready R C M) (hC : 0 < C) (G : ℝ → ℝ)
    (hH : H.Inside) (hr : 1 ≤ r) (hx : r ≤ x) {y : ℝ} (hy : x ≤ y) :
    R.cost G H r y ≤ C * R.cost G H r x := by
  have ht := R.radius_pos (hr.trans hx)
  have hs := R.radius_pos ((hr.trans hx).trans hy)
  have hd := (R.prediction_depends G hH h.mesh hr hx).mono
    (Finset.coe_subset.mpr (show R.boundary x ⊆ box (R.radius x) from Finset.sdiff_subset))
  exact (freePrediction_le_inner R.β hs (R.radius_mono hy) (R.probe G H r)).trans
    ((h.pin _ ht).cubes h.nonneg hC ht (R.radius_mono hy) hd)

theorem Ready.full (h : Ready R C M) (hC : 0 < C) (G : ℝ → ℝ)
    (hH : H.Inside) (hr : 1 ≤ r) (hx : r ≤ x) {y : ℝ} (hy : x ≤ y) :
    fullPrediction R.β (R.radius y) (R.probe G H r) ≤ C * (C * R.cost G H r x) := by
  have ht := R.radius_pos ((hr.trans hx).trans hy)
  have hd := (R.prediction_depends G hH h.mesh hr (hx.trans hy)).mono
    (Finset.coe_subset.mpr (show R.boundary y ⊆ box (R.radius y) from Finset.sdiff_subset))
  exact ((h.pin _ ht).whole h.nonneg hC ht hd).trans
    (mul_le_mul_of_nonneg_left (h.free hC G hH hr hx hy) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify
end
