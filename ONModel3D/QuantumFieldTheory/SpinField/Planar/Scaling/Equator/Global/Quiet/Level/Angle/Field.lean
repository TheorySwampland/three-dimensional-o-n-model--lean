module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Trace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! The field at time zero behind a positive heat is a bounded operator. The
averages in real time of the cut-off traces converge to its average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open Rigid.Special.Axis Rigid.Special.Axis.Margin
open Rigid.Special.Axis.Probe
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (b : Mark hm)

local notation "C" => Margin.clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ in
/-- The trace of a mark behind the heat, without cutoff. -/
theorem exists_heated {s : ℝ} (hs : 0 < s) : ∃ T : space Q →L[ℂ] space Q,
    ∀ x, Tendsto (fun n => b.op (level_pos n) (C (s*Complex.I) x)) atTop (𝓝 (T x)) := by
  choose T hT using fun x => op_converges b (fun n =>
    op_heat_bound r hν hS ha hl hn hu hv ht he hp hQ b hs n x)
  let g (n : ℕ) : space Q →L[ℂ] space Q := (b.op (level_pos n)).comp (C (s*Complex.I))
  exact ⟨continuousLinearMapOfTendsto g (f := T) (tendsto_pi_nhds.mpr hT),hT⟩

theorem clock_swap {s : ℝ} (hs : 0 ≤ s) (u : ℝ) (x : space Q) :
    C (-(u:ℂ)) (C (s*Complex.I) x) = C (s*Complex.I) (C (-(u:ℂ)) x) := by
  have h₁ := (H).add (z := -(u:ℂ)) (w := s*Complex.I) (by simp) (by simpa using hs)
  have h₂ := (H).add (z := s*Complex.I) (w := -(u:ℂ)) (by simpa using hs) (by simp)
  have h := h₁.symm.trans ((congrArg (C) (add_comm _ _)).trans h₂)
  exact DFunLike.congr_fun h x

include hp hQ in
/-- The averaged cut-off traces converge behind the heat. -/
theorem pulse_heated {s : ℝ} (hs : 0 < s) {T : space Q →L[ℂ] space Q}
    (hT : ∀ x, Tendsto (fun n => b.op (level_pos n) (C (s*Complex.I) x)) atTop (𝓝 (T x)))
    (x : space Q) :
    Tendsto (fun n => b.pulse H (level_pos n) (C (s*Complex.I) x)) atTop
      (𝓝 (average H b.temporal_smooth.continuous b.temporal_compact T x)) := by
  have hx (n : ℕ) : b.pulse H (level_pos n) (C (s*Complex.I) x) =
      ∫ u : ℝ, b.temporal u • C u (b.op (level_pos n) (C (s*Complex.I) (C (-(u:ℂ)) x))) := by
    rw [Mark.pulse,average_apply]
    refine integral_congr_ae (.of_forall fun u => ?_)
    change b.temporal u • C u (b.op (level_pos n) (C (-(u:ℂ)) (C (s*Complex.I) x))) = _
    rw [clock_swap r hν hS ha hl hn hu hv ht he hs.le]
  simp_rw [hx]
  rw [average_apply]
  let R := Real.sqrt (rate Q b.plane s) * ‖x‖
  refine tendsto_integral_of_dominated_convergence (fun u => ‖b.temporal u‖ * R) (fun n => ?_)
    ((b.temporal_smooth.continuous.integrable_of_hasCompactSupport b.temporal_compact).norm.mul_const _)
    (fun n => .of_forall fun u => ?_) (.of_forall fun u => ?_)
  · exact (average_integrable H b.temporal_smooth.continuous b.temporal_compact
      ((b.op (level_pos n)).comp (C (s*Complex.I))) x).aestronglyMeasurable
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((C (u:ℂ)).le_of_opNorm_le ((H).bound (by simp)) _).trans ?_
    rw [one_mul]
    refine (op_heat_bound r hν hS ha hl hn hu hv ht he hp hQ b hs n _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact ((C (-(u:ℂ))).le_of_opNorm_le ((H).bound (by simp)) _).trans_eq (one_mul _)
  · exact (((C (u:ℂ)).continuous.tendsto _).comp (hT _)).const_smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
