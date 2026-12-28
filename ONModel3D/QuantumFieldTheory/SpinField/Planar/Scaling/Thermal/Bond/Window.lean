module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Orientation

/-! The true wall prediction of an inner magnetic window. Its pairing
against an outer magnetic observation is known from the weak law.
Thus an upper bound for its predicted second moment gives a strong
error estimate, without requiring a limit for the magnetic prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)

/-- The magnetic template is observed on the same lattice as the bond. -/
def window (n : ℕ) (hn : 0 < n) (a : ℝ) (W : Test) : Vector ν :=
  ContinuousMap.toLp 2 ν.toMeasure ℝ
    ⟨_, continuous_resample betaChi (ball (width a n))
      (sample ν hS f (reciprocal n hn) W)⟩

variable {ν hS f} {Q : FieldLaw 2} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    {a b : ℝ} {W F : Test} {n : ℕ}

theorem window_read (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n)
    (hF : Annular a F) :
    ⟪window ν hS f n hn a W, read ν hS f (reciprocal n hn) F⟫_ℝ =
      ⟪read ν hS f (reciprocal n hn) W, read ν hS f (reciprocal n hn) F⟫_ℝ := by
  rw [real_inner_comm, real_inner_comm (read ν hS f _ F), window, read, read,
    ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial, ContinuousMap.coe_mk]
  exact (exterior_pair hν _ _ _ (sample_near ν hS f hn hF le_rfl)).symm

theorem window_test (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hF : Annular a F) (W : Test) :
    Tendsto (fun i => ⟪window ν hS f (u i) (hup i) a W,
      read ν hS f (reciprocal (u i) (hup i)) F⟫_ℝ) atTop (𝓝 ⟪probe Q W, probe Q F⟫_ℝ) :=
  ((strong_read hS f hup ν Q W).inner hc (strong_read hS f hup ν Q F)).congr
    fun i => (window_read hν (hup i) hF).symm

theorem window_error (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hF : Annular a F) {B δ : ℝ} (hδ : 0 < δ)
    (hb : B - 2 * ⟪probe Q W, probe Q F⟫_ℝ + ‖probe Q F‖ ^ 2 < δ ^ 2)
    (hw : ∀ᶠ i in atTop, ‖window ν hS f (u i) (hup i) a W‖ ^ 2 ≤ B) :
    ∀ᶠ i in atTop, ‖window ν hS f (u i) (hup i) a W -
      read ν hS f (reciprocal (u i) (hup i)) F‖ < δ := by
  have ht := ((tendsto_const_nhds (x := B)).sub
    ((window_test (hS := hS) hν hc hF W).const_mul 2)).add (tendsto_read_sq ν hS f hc F)
  filter_upwards [hw,ht.eventually_lt_const hb] with i hi hj
  apply lt_of_pow_lt_pow_left₀ 2 hδ.le
  rw [norm_sub_sq_real]
  exact lt_of_le_of_lt (add_le_add (sub_le_sub hi le_rfl) le_rfl) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
