module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Traces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cutoff bounds for one trace hold simultaneously for any fixed
finite list of letters and independently varying truncation heights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (Plane)
open Recovery.Plane (Realization space)
open Transfer (planePair)
open Equator.Loop.Time
open scoped Topology

private theorem small_bound {s D P T C : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hT : T ≤ C * s^(-(2:ℝ))) :
    1 + 2 * (2 * (D + P * T)) ≤ (1 + 4 * (D + P * C)) * s^(-(2:ℝ)) := by
  have h₁ : 1 ≤ s^(-(2:ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs' (by norm_num)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hD,mul_le_mul_of_nonneg_left hT hP]

namespace Traces

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)


variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} (T : Traces hm)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hp hQ

local notation "C" => clock r hν hS ha hl hn hu hv ht he

theorem controlled {k : ℕ} (b : Fin k → Letter) (c : ℕ → Fin k → ℝ)
    (hc : ∀ n i, 0 < c n i) (h₁ : ∀ n i, 1 ≤ c n i) :
    ∃ A, Controlled C (fun n i => T.op (b i) (hc n i)) A := by
  let D (i) := planePair Q (b i).plane (b i).plane 0
  let P (i) := (∫ x, (b i).plane x)^2
  obtain ⟨B,hB,hb⟩ := Transfer.tail_bound hν hS hp hQ
  let A (i) := 1 + 4 * (D i + P i * B)
  have hD (i) : 0 ≤ D i := Transfer.planePair_nonneg hν hS hp hQ (b i).plane_nonneg _
  have hP (i) : 0 ≤ P i := sq_nonneg _
  have hA (i) : 0 ≤ A i := by
    have h := add_nonneg (hD i) (mul_nonneg (hP i) hB)
    unfold A
    linarith only [h]
  refine ⟨∑ i, A i,Finset.sum_nonneg (fun i _ => hA i),fun n i s hs hs' => ?_⟩
  have hnorm := trim_bound r hν hS ha hl hn hu hv ht he hp hQ hm
    (b i).plane_smooth (b i).plane_compact (b i).plane_nonneg
    (T.limit (b i).color (b i).level (b i).point.2)
    (T.measurable (b i).color (b i).level (b i).point.2)
    (T.real (b i).color (b i).level (b i).point.2) hs (hc n i) (h₁ n i)
  have ha' : A i ≤ ∑ j, A j :=
    Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_univ i)
  rw [damp,clock_heat r hν hS ha hl hn hu hv ht he hs]
  exact hnorm.trans ((small_bound hs hs' (hD i) (hP i) (hb s hs hs')).trans
    (mul_le_mul_of_nonneg_right ha' (Real.rpow_nonneg hs.le _)))

end Traces

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
