module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Record.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! The physical level is bounded below in magnetic units at each fixed multiple of the width. -/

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


open Length.Weak (level_pos level_sq)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)

include hd in
theorem level_lower {k : ℕ} (hk : 0 < k) :
    ∃ c > (0:ℝ), ∀ᶠ i in atTop,
      c ≤ m.unit r i * Length.Weak.level (m.β i) (k*m.u i) := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hu : Tendsto (fun i => ((k*m.u i:ℕ):ℝ)/m.u i) atTop (𝓝 (k:ℝ)) := by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (m.pos i) : (0:ℝ) < m.u i).ne']
  have hv := m.unit_axis r hd hk' hu
  have hp := pointDecayConstant_pos
  let T := (k:ℝ)^(-2*Δ)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨Real.sqrt (T / pointDecayConstant),by positivity,?_⟩
  filter_upwards [hv.eventually_const_le (show T < 2*T by linarith only [ht])] with i hi
  have hb := Length.in_band (m.rows i).band
  have hs : 1 ≤ k*m.u i := Nat.mul_pos hk (m.pos i)
  have ha : Critical.Drop.axial (m.law i) (k*m.u i) ≤
      pointDecayConstant * Length.Weak.level (m.β i) (k*m.u i) ^ 2 := by
    rw [level_sq hb]
    exact Record.Axis.regular_upper (free_regular hb) hs
  apply le_of_sq_le_sq _ (mul_pos (m.unit_pos r i) (level_pos hb hs)).le
  rw [Real.sq_sqrt (by positivity),mul_pow,div_le_iff₀' hp,mul_left_comm]
  exact hi.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
