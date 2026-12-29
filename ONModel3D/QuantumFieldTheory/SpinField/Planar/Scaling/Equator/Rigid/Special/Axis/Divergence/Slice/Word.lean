module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock.Law
import Mathlib.Tactic.Ring

/-! An ordered product of phases of time-zero readings, taken at positive
times, projects to the chain of heat gaps and phases on the time-zero
space of the magnetic field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Probe (chain increments increments_zero increments_succ)
open Recovery.Plane (Realization space planeSpace futureSpace project future stationary supported vacuum vacuum_ae)
open Recovery.Plane.Embedding (translation)
open Recovery.Strong.Magnetic (info)
open Margin (clock)
open Margin.Sequence (Reading timePull timePull_apply project_timePull)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Selection.Letter.Packet.Field.Annulus (move move_add)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

/-- The product of the phases in the field space, one gap after another. -/
private def bulk : (k : ℕ) → (Fin k → ℝ) → (Fin k → Reading Q zeroRecord) → (Fin k → ℝ) → Lp ℂ 2 Q.toMeasure
  | 0, _, _, _ => (vacuum Q).val
  | k+1, d, B, c => timePull hν hS ha hl (d 0)
      (phase (B 0).ambientMul (c 0) (bulk k (Fin.tail d) (Fin.tail B) (Fin.tail c)))

private def depth : (k : ℕ) → (Fin k → ℝ) → Fin k → ℝ
  | 0, _ => fun i => i.elim0
  | k+1, d => Fin.cons (d 0) fun i => d 0 + depth k (Fin.tail d) i

private theorem depth_increments (k : ℕ) (s : Fin k → ℝ) (c : ℝ) :
    depth k (increments fun i => s i - c) = fun i => s i - c := by
  induction k generalizing c with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hh : Fin.tail (increments fun i => s i - c) = increments (fun i => s i.succ - s 0) := by
        funext j
        cases k with
        | zero => exact j.elim0
        | succ k =>
          cases j using Fin.cases with
          | zero => change increments _ (0 : Fin (k+1)).succ = _; rw [increments_succ,increments_zero]; simp
          | succ j =>
            change increments _ (j.succ).succ = _
            rw [increments_succ,increments_succ,Fin.succ_castSucc]
            ring
      change (s 0 - c) + depth k (Fin.tail (increments fun i => s i - c)) i = _
      rw [hh,ih (fun i => s i.succ) (s 0)]
      ring

private theorem bulk_ae (k : ℕ) (d : Fin k → ℝ) (B : Fin k → Reading Q zeroRecord) (c : Fin k → ℝ) :
    ⇑(bulk hν hS ha hl k d B c) =ᵐ[Q.toMeasure] fun w =>
      ∏ i, Complex.exp (Complex.I * c i * (B i).value (move (Pi.single 0 (depth k d i)) w)) := by
  induction k with
  | zero =>
    filter_upwards [vacuum_ae Q] with w hw
    rw [Fin.prod_univ_zero]
    exact hw
  | succ k ih =>
    let Y := bulk hν hS ha hl k (Fin.tail d) (Fin.tail B) (Fin.tail c)
    have hs := (stationary hν hS ha hl (Pi.single 0 (d 0))).quasiMeasurePreserving
    filter_upwards [timePull_apply hν hS ha hl (d 0) (phase (B 0).ambientMul (c 0) Y),
      hs.ae_eq_comp (phase_ae (B 0).ambientMul_apply (c 0) Y),hs.ae_eq_comp (ih _ _ _)] with w h₁ h₂ h₃
    change timePull hν hS ha hl (d 0) (phase (B 0).ambientMul (c 0) Y) w = _
    simp only [Function.comp_apply] at h₂ h₃
    rw [h₁,h₂,h₃,Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => ?_)
    rw [move_add,← Pi.single_add,
      show depth k (Fin.tail d) i + d 0 = depth (k+1) d i.succ from add_comm _ _]
    rfl

include hn in
private theorem bulk_project (k : ℕ) (d : Fin k → ℝ) (hd : ∀ i, 0 < d i)
    (B : Fin k → Reading Q zeroRecord) (c : Fin k → ℝ) :
    bulk hν hS ha hl k d B c ∈ futureSpace Q ∧ project Q (bulk hν hS ha hl k d B c) =
      chain (clock r hν hS ha hl hn hu hv ht he) (vacuum Q) k (fun i => Complex.I * (d i : ℂ))
        (fun i => phase (B i).multiplier (c i)) := by
  induction k with
  | zero =>
    exact ⟨supported hν hS ha hl hn (vacuum Q).property,
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (vacuum Q).property)⟩
  | succ k ih =>
    obtain ⟨hf,hp⟩ := ih (Fin.tail d) (fun i => hd i.succ) (Fin.tail B) (Fin.tail c)
    let Y := bulk hν hS ha hl k (Fin.tail d) (Fin.tail B) (Fin.tail c)
    have hY : phase (B 0).ambientMul (c 0) Y ∈ futureSpace Q := by
      have hB := supported hν hS ha hl hn ((B 0).multiplier (vacuum Q)).property
      have hBe : ⇑((B 0).multiplier (vacuum Q)).val =ᵐ[Q.toMeasure] fun w => ((B 0).value w : ℂ) := by
        filter_upwards [(B 0).multiplier_apply (vacuum Q),vacuum_ae Q] with w h₁ h₂
        rw [h₁,h₂,mul_one]
      refine mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
      have hm := (mem_lpMeas_iff_aestronglyMeasurable.mp hB).congr hBe
      have hc : Continuous fun x : ℂ => Complex.exp (Complex.I * c 0 * x) := by fun_prop
      exact ((hc.comp_aestronglyMeasurable hm).mul
        (mem_lpMeas_iff_aestronglyMeasurable.mp hf)).congr (phase_ae (B 0).ambientMul_apply (c 0) Y).symm
    refine ⟨Margin.Sequence.timePull_future hν hS ha hl (hd 0) hY,?_⟩
    change project Q (timePull hν hS ha hl (d 0) (phase (B 0).ambientMul (c 0) Y)) = _
    have hh := Margin.clock_heat r hν hS ha hl hn hu hv ht he (hd 0)
    rw [project_timePull hν hS ha hl hn (hd 0) hY,← hh,
      ← phase_intertwine (project Q) (fun x => ((B 0).project_ambientMul x).symm) (c 0) Y,hp,chain,
      mul_comm Complex.I]
    rfl

include r hν hS ha hl hn hu hv ht he in
/-- Ordered phases at the times s, read from the time-zero plane. -/
theorem word {k : ℕ} (s : Fin k → ℝ) (hs : ∀ i, 0 < increments s i)
    (B : Fin k → Reading Q zeroRecord) (c : Fin k → ℝ) :
    ∃ X : Lp ℂ 2 Q.toMeasure, X ∈ futureSpace Q ∧
      (⇑X =ᵐ[Q.toMeasure] fun w =>
        ∏ i, Complex.exp (Complex.I * c i * (B i).value (move (Pi.single 0 (s i)) w))) ∧
      project Q X = chain (clock r hν hS ha hl hn hu hv ht he) (vacuum Q) k
        (fun i => Complex.I * ((increments s i : ℝ) : ℂ)) (fun i => phase (B i).multiplier (c i)) := by
  have hd := depth_increments k s 0
  simp only [sub_zero] at hd
  obtain ⟨hf,hp⟩ := bulk_project r hν hS ha hl hn hu hv ht he k (increments s) hs B c
  refine ⟨_,hf,?_,hp⟩
  have h := bulk_ae hν hS ha hl k (increments s) B c
  rwa [hd] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
