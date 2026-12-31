module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The order-two mesh conversion absorbs the magnetic
normalization ratio, uniformly down to one-site scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Root (nearest shiftedCell measurableSet_shiftedCell measurable_nearest)
open Mesh.Root.Pulse.Cell (shifted_integral shifted_iff)
open scoped Topology ContDiff Convolution

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
variable {a b : Spacing} {x : Point 2}
open Insertion (Frame)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Peak.Wall (terminal)
open Real (exp log)
open Selection.Speed (error)
variable {F : Frame} {ξ K t : ℝ} {V : ℝ → Raw}

theorem ratio_exp (hn : 0 < n) (t : ℝ) : ratio (spacing t) n * exp t = n := by
  change exp (-t) / (mesh n).val * exp t = _
  rw [mesh_val hn,Real.exp_neg,div_inv_eq_mul,mul_comm _ (exp t),mul_inv_cancel_left₀ (Real.exp_pos t).ne']

theorem unit_exact (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) :
    Gap.Report.unit ν n = (n:ℝ)^3 / (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val := by
  let Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val
  have hz : 0 < Z := (varianceUnit ν _ _).property
  have hu := Gap.Report.unit_pos hν hn
  have hp := Threshold.boxSum_pos hν n
  have he : Z^2 * boxSum ν n = (n:ℝ)^3 := susceptibility_eq (Threshold.twoPoint_nonneg hν) hn
  apply (sq_eq_sq₀ hu.le (div_nonneg (by positivity) hz.le)).mp
  rw [Gap.Report.unit,Real.sq_sqrt (by positivity),div_pow,eq_div_iff (pow_pos hz 2).ne']
  calc
    _ = (n:ℝ)^3 * (Z^2 * boxSum ν n) := by ring
    _ = _ := by rw [he]; ring

theorem multiplier_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ {F : Frame} {n : ℕ}, F.ν = ν → 0 < n → ratio (spacing F.t) n ≤ 1 →
      multiplier F (varianceUnit ν (Threshold.twoPoint_nonneg hν)) n ≤ C := by
  obtain ⟨C,hC,hc⟩ := Insertion.unit_cost hν
  refine ⟨C,hC,?_⟩
  intro F n he hn hq
  let q := ratio (spacing F.t) n
  have hq' : 0 < q := ratio_pos ..
  have hx : q * exp F.t = n := ratio_exp hn _
  have hu := hc F.t q ⟨hq',hq⟩ (by rw [hx]; exact Nat.one_le_cast.mpr hn)
  rw [hx,Nat.ceil_natCast,unit_exact hν hn] at hu
  have hl : Insertion.expense q ≤ q := by
    simpa only [Insertion.expense,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hq' hq (by norm_num : (1:ℝ) ≤ 9/4)
  apply le_of_mul_le_mul_right _ hq'
  refine le_trans (le_of_eq ?_) (hu.trans (mul_le_mul_of_nonneg_left hl hC.le))
  rw [multiplier,he,← hx]
  change q^2 / _ * q = _
  rw [mul_pow]
  have ht := Real.exp_pos F.t
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
