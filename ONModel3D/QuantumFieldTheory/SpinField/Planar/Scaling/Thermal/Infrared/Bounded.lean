module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! Control any bounded test of the inner prediction by the free-box
wall cost. The cut can be made at a different radius on every mesh. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter MeasureTheory Infrared StatisticalMechanics StatisticalMechanics.PhaseDiagram

namespace Infrared

variable {C β : ℝ} {n : ℕ}

/-- Fixed-temperature free volume limit of the single-cube cut. -/
theorem Pinning.whole (h : Pinning β n C) (hβ : 0 ≤ β) (hC : 0 < C)
    (hn : 0 < n) {X : Observable} (hx : DependsOn X (box n : Set Site)) :
    (∫ σ, |X σ| ∂(XY.freeState β).toMeasure) ≤
      C * ∫ σ, |X σ| ∂(XY.freeLaw β (box (4*n))).toMeasure := by
  have ht : Tendsto (fun k : ℕ => 4*k) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp only [id_eq]; omega) tendsto_id
  have hu := ((ProbabilityMeasure.continuous_integral_continuousMap |X|).tendsto _).comp
    ((XY.tendsto_freeLaw hβ eventually_subset_box).comp ht)
  exact le_of_tendsto hu ((eventually_ge_atTop n).mono fun _ hk => h.cubes hβ hC hn hk hx)

/-- A single constant for all bounded exterior tests at each wall. -/
def BoundedTests (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (C : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ (r s z : ℝ), 1 ≤ r → r ≤ s → 0 ≤ z →
    ∀ Y : Observable, (∀ σ, |Y σ| ≤ 1) →
      |pairing (L i).state (z • (L i).prediction G H r s) Y| ≤ C * (z * (L i).cost G H r s)

theorem BoundedTests.subseq {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole}
    (h : BoundedTests L G H C) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BoundedTests (L ∘ φ) G H C := hφ.eventually h

end Infrared

/-- Bounded magnetic records at shrinking radii use the same cylinder
twist bound as the original outer dipole. -/
theorem HeatedLimit.boundedTests {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S) (hT : Tendsto T atTop atTop)
    (hq : 0 < q) (hB : Current.BoundedTwist)
    (G : ℝ → ℝ) {H : Dipole} (hH : H.Inside) :
    ∃ C > (0 : ℝ), BoundedTests (h.lattice hS) G H C := by
  obtain ⟨C, hC, hc⟩ := Stress.Fixed.Construction.WallGate.heatedPinning hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [h.strict.tendsto_atTop.eventually
    (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq),
    h.strict.tendsto_atTop.eventually_ge_atTop 3] with i hi hn r s z hr hs hz Y hy
  let R := h.lattice hS i
  let X := R.prediction G H r s
  have hp := R.radius_pos (hr.trans hs)
  have hd : DependsOn X (box (R.radius s) : Set Site) :=
    (R.prediction_depends G hH hn hr hs).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hu := Pinning.whole (hc _ hi.1.le hi.2.le _ hp) hi.1.le hC hp hd
  have he := pairing_error R.state (z • X) 0 Y hy
  have h₀ : Infrared.pairing R.state 0 Y = 0 := by simp [Infrared.pairing]
  simp only [h₀, sub_zero, ContinuousMap.zero_apply, ContinuousMap.smul_apply, smul_eq_mul,
    abs_mul, abs_of_nonneg hz, integral_const_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hu hz).trans_eq (mul_left_comm z C _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
