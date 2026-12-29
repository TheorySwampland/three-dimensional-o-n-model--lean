module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Unsmear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Euclidean
import Mathlib.Tactic.Linarith

/-! An orthogonal vector annihilates every positive-time Euclidean
word of the actual plane readings. The passage to unsmeared letters
uses the operator norm convergence of the damped clips. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Margin QFTInfra.WightmanAxiom
open Probe (Letter Slice Traces level_pos level_top chain damp rate trim_gap)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {M : MomentFamily 2} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0:ℝ), line Q s ≤ line Q 1 * s ^ (-q))

local notation "C" => clock r hν hS ha hl hn hu hv ht he
local notation "H" => Probe.physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

theorem damp_limit {hm : RepresentsMoments Q M} (T : Traces hm) (b : Letter)
    {s : ℝ} (hs : 0 < s) :
    ∃ L, Tendsto (fun n => damp C s (T.op b (level_pos n))) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hl₀ : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * rate Q b.plane q s) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using
      (tendsto_inv_atTop_zero.comp level_top).mul_const (rate Q b.plane q s)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl₀.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun m hm' n hn' => ?_⟩
  have hg := trim_gap r hν hS ha hl hn hu hv ht he hp hQ hm hq h₂ hy hd
    b.plane_smooth b.plane_compact b.plane_nonneg (T.limit b.color b.level b.point.2)
    (T.measurable b.color b.level b.point.2) (T.real b.color b.level b.point.2)
    hs (level_pos m) (level_pos n)
  simp only [dist_eq_norm_sub,damp,clock_heat r hν hS ha hl hn hu hv ht he hs]
  refine hg.trans_lt ?_
  rw [add_mul,← add_halves ε]
  exact add_lt_add (hN m hm') (hN n hn')

theorem bare_word {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hM : Reconstructs Q M W) (T : Traces hM.1)
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))
    (u : space Q) (hU : ∀ x, ⟪u,I x⟫_ℂ = 0)
    (k : ℕ) (b : Fin k → Letter) (d : Fin k → ℝ) (hpos : ∀ i, 0 < d i) :
    Tendsto (fun n => ⟪u,chain C (vacuum Q) k (fun i => Complex.I * (d i : ℂ))
      (fun i => T.op (b i) (level_pos n))⟫_ℂ) atTop (𝓝 0) := by
  apply (H).remove_average (z := fun i => Complex.I * (d i : ℂ))
    (B := fun n i => T.op (b i) (level_pos n)) (fun i => by simpa using hpos i)
    (fun i _ hs => damp_limit r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd T (b i) hs)
  intro m
  let w (i : Fin k) : Slice :=
    ⟨b i, slabTime m, Probe.slab_smooth_time m, Probe.slab_compact_time m⟩
  exact euclidean_chain_inner_zero_of_letters r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd
    hM T hr had hw hM.2.2.2.1 I hI u hU w d hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
