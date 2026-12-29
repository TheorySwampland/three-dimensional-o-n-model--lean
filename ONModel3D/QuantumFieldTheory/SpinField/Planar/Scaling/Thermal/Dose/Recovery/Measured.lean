module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Power

/-! The measured magnetic laws alone determine the oriented bond source.
Bond recovery gives a power lower bound for the heat unit with exponent
below eleven quarters. The intrinsic record at a larger exponent then
diverges, which calibrates the annular window on every cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Equator.Rigid (Measured)
open Uniqueness.Rank.Radial.Wall.Read.Word
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}

theorem record_diverges (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hb : Bond.Recovers ν hS f) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun i => Bond.width 1 (u i) ^ (23/8:ℝ) * Bond.D ν (Bond.width 1 (u i))) atTop atTop := by
  obtain ⟨d,c,_,hd,hc,hl⟩ :=
    (hb.onClusters hν hf).lower_power hν hS hf (fun _ he => he.2)
  refine ⟨fun i => 4*(i+1),fun i j h => by dsimp only; omega,?_⟩
  have hw (i : ℕ) : Bond.width 1 (4*(i+1)) = ((i+1:ℕ):ℝ) := by
    rw [Bond.width]
    push_cast
    ring
  have hr := (hb.calibration hν hf).comp (tendsto_add_atTop_nat 1)
  have hp := Unit.p_pos hν 1
  have hk : 0 < c * Unit.p ν 1 / 2 := by positivity
  have ht : Tendsto (fun i : ℕ => c * Unit.p ν 1 / 2 * ((i+1:ℕ):ℝ) ^ (23/8-d)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith only [hd])).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop hk
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [hr.eventually (eventually_le_nhds (show (1:ℝ) < 2 by norm_num))] with i hi
  have hn : 0 < ((i+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  have hD := Bond.D_pos hν ((i+1:ℕ):ℝ)
  have hi' : Unit.p ν (i+1) ≤ 2 * Bond.D ν ((i+1:ℕ):ℝ) := (div_le_iff₀ hD).mp hi
  have h := hl 1 (i+1) Nat.one_pos (by omega)
  rw [Nat.cast_one,Real.div_rpow zero_le_one hn.le,Real.one_rpow] at h
  have he : ((i+1:ℕ):ℝ) ^ (23/8-d) = ((i+1:ℕ):ℝ) ^ (23/8:ℝ) * (1 / ((i+1:ℕ):ℝ) ^ d) := by
    rw [Real.rpow_sub hn]
    ring
  rw [hw,he]
  have hu : c * (1 / ((i+1:ℕ):ℝ) ^ d) * Unit.p ν 1 / 2 ≤ Bond.D ν ((i+1:ℕ):ℝ) := by
    linarith only [h,hi']
  exact (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hn.le (23/8))).trans_eq' (by ring)

/-- Every measured magnetic cluster law carries the calibrated window. -/
theorem annular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) : Annular ν hS f := by
  have hb := Variable.Start.recovers hν hS hf hw
  obtain ⟨K,hK,hm⟩ := Start.cover_measured hν hS hf hw (ρ := 23/8) (by norm_num) (by norm_num)
    (record_diverges hν hf hb)
  exact Bond.Single.Germ.annular hν hS hf hw fun _ hQ g =>
    Start.saturated_of_cover hν hS hf hw (by norm_num) (by norm_num) hK hm hQ g

theorem annularSource (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hw : Measured ν S f) : Bond.AnnularSource ν hS f :=
  (annular hν hS hf hw).source hν hf hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
