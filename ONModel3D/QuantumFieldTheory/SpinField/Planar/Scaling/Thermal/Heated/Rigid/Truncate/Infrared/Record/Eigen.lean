module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Centre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Reading

/-! A record valid at every fractional width has a single radial degree at its center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}

open Horizon.Plane (innerWord innerWord_vector)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {l : ℕ → Observable → ℝ} {W : Ultrafilter ℕ} {x : Magnetic r.K Δ}

include hd

theorem decay (h : AtCentre m.u m.β l) (hW : (W : Filter ℕ) ≤ atTop)
    (hx : m.Represents r l W x) : Decays (95/32:ℝ) x := by
  obtain ⟨C,hC,hb⟩ := h.bound
  intro a
  obtain ⟨B,hB,hf⟩ := m.inner_bound r hd a
  refine ⟨C * (3:ℝ)^(95/32:ℝ) * B,by positivity,fun t ht => ?_⟩
  have hh := (hx _ _ (m.tracks_round (innerWord ht a))).const_mul (energy Δ a.length t)
  rw [flow_symm hd.geometry.conformal hd.geometry.bounded ht,← innerWord_vector hd.geometry ht,
    real_inner_smul_right]
  refine le_of_tendsto hh.abs (Eventually.filter_mono hW ?_)
  filter_upwards [hf t ht,h.reader,hb 2 le_rfl t ht.1,m.innerWidth_bounds ht] with i hi hr hu hw
  have hh := hu _ hw.1 hw.2.1 _ (m.inner_continuous r a ht i) hi.1
  rw [innerTest,hr.smul _ _ (m.continuous_sample r _ _ i)] at hh
  refine hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hw.2.2 (by norm_num : (0:ℝ) ≤ 95/32)) hC.le)
      hi.2 (high_nonneg ..) (by have := ht.1; positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) ht.1.le]
  ring

theorem eigen_reading (h : AtCentre m.u m.β l) (hW : (W : Filter ℕ) ≤ atTop) :
    ∃ x, Eigen (magneticExtension r.K) Δ (95/32) x ∧ m.Represents r l W x := by
  obtain ⟨x,hx,hr⟩ := m.reading r hd (h.power m.pos) h.reader (by norm_num) le_rfl hW
  exact ⟨x,(m.decay r hd h hW hr).eigen hd.geometry.conformal hd.geometry.bounded
    (hd.finite _) hx,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
