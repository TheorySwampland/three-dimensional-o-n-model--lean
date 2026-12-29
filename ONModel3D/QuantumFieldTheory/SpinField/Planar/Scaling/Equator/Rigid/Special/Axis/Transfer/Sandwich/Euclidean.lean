module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneClock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading
import Mathlib.Tactic.Ring

/-! The physical ordered tube amplitude has the Markov vacuum moment on its Euclidean slice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WickRotationReconstruction
open Probe (chain gaps increments increments_zero increments_succ)
open Margin.Sequence (Reading Steps value vacuum_expect)
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (translation)
open Equator.Loop.Time
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {k : ℕ}

private theorem gaps_wickRotate (y : Config 2 k) (i : Fin k) :
    gaps (wickRotate y) i = ((increments (fun j => y j 0) i : ℝ) : ℂ) * Complex.I := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    cases i using Fin.cases with
    | zero => simp [gaps,increments_zero,wickRotate,mul_comm]
    | succ j => simp [gaps,increments_succ,wickRotate,mul_sub,mul_comm]

private theorem increments_pos {y : Config 2 k}
    (hy : y ∈ orderedPositiveTimeRegion 2 k) (i : Fin k) :
    0 < increments (fun j => y j 0) i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    cases i using Fin.cases with
    | zero => rw [increments_zero]; exact (hy 0).1
    | succ j =>
      rw [increments_succ]
      exact sub_pos.mpr ((hy j.castSucc).2 j.succ Fin.castSucc_lt_succ)

private def orderedSteps (t : ℝ) (s : Fin k → ℝ) (U : Fin k → Reading Q zeroRecord) : Steps Q :=
  List.ofFn fun i => (if i.val = 0 then s i - t else increments s i,U i)

private theorem orderedSteps_cons (t : ℝ) (s : Fin (k+1) → ℝ)
    (U : Fin (k+1) → Reading Q zeroRecord) :
    orderedSteps t s U = (s 0-t,U 0) :: orderedSteps (s 0) (Fin.tail s) (Fin.tail U) := by
  rw [orderedSteps,List.ofFn_succ,orderedSteps]
  simp only [Fin.val_zero,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false]
  congr 1
  congr 1
  funext j
  apply Prod.ext
  · cases k with
    | zero => exact Fin.elim0 j
    | succ k =>
      cases j using Fin.cases with
      | zero => rw [increments_succ]; rfl
      | succ i => simp only [increments_succ,Fin.val_succ,Nat.succ_ne_zero,ite_false]; rfl
  · rfl

private theorem value_orderedSteps (t : ℝ) (s : Fin k → ℝ) (U : Fin k → Reading Q zeroRecord)
    (ω : Field 2) :
    value (orderedSteps t s U) (fun _ => 1) t ω =
      ∏ i, ((U i).value (move (Pi.single 0 (s i)) ω) : ℂ) := by
  induction k generalizing t with
  | zero => simp [orderedSteps,value]
  | succ k ih =>
    rw [orderedSteps_cons,value,show t+(s 0-t) = s 0 by ring,ih,Fin.prod_univ_succ]
    rfl

private theorem orderedSteps_zero (s : Fin k → ℝ) (U : Fin k → Reading Q zeroRecord) :
    orderedSteps 0 s U = List.ofFn (fun i => (increments s i,U i)) := by
  unfold orderedSteps
  congr 1
  funext i
  by_cases hi : i.val = 0 <;> simp [increments,hi]

private theorem chain_eq_word (C : ℂ → space Q →L[ℂ] space Q)
    (T : ℝ → space Q →L[ℂ] space Q) (z : Fin k → ℂ) (d : Fin k → ℝ)
    (U : Fin k → Reading Q zeroRecord) (hC : ∀ i, C (z i) = T (d i)) :
    chain C (vacuum Q) k z (fun i => (U i).multiplier) =
      Margin.Sequence.word T (List.ofFn fun i => (d i,U i)) (vacuum Q) := by
  induction k with
  | zero => simp [chain,Margin.Sequence.word]
  | succ k ih =>
    rw [chain,List.ofFn_succ,Margin.Sequence.word,hC 0]
    exact congrArg (fun v => T (d 0) ((U 0).multiplier v))
      (ih (Fin.tail z) (Fin.tail d) (Fin.tail U) (fun i => hC i.succ))

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {S : LatticeFamily} {Z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S Z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S Z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U₀ : Ultrafilter ℕ} (hu : (U₀ : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U₀)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "C" => Margin.clock r hν hS ha hl hn hu hv ht he
local notation "T" => fun s : ℝ => translation hν hS ha hl (Pi.single 0 s)

theorem amplitude_wickRotate (U : Fin k → Reading Q zeroRecord)
    {y : Config 2 k} (hy : y ∈ orderedPositiveTimeRegion 2 k) :
    Probe.amplitude C (vacuum Q) (fun i => (U i).multiplier) (wickRotate y) =
      ((∫ w, ∏ i, (U i).value (move (Pi.single 0 (y i 0)) w) ∂Q.toMeasure : ℝ) : ℂ) := by
  let s (i : Fin k) := y i 0
  have hsteps : ∀ b ∈ orderedSteps 0 s U, 0 < b.1 := by
    rw [orderedSteps_zero]
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact increments_pos hy i
  have hC (i : Fin k) : C (gaps (wickRotate y) i) = T (increments s i) := by
    rw [gaps_wickRotate]
    exact Margin.clock_heat r hν hS ha hl hn hu hv ht he (increments_pos hy i)
  have h := vacuum_expect hν hS ha hl hn (Reading.one Q zeroRecord) (orderedSteps 0 s U) hsteps
  rw [Reading.one_multiplier] at h
  rw [Probe.amplitude,chain_eq_word C T _ _ U hC,← orderedSteps_zero,h,← integral_complex_ofReal]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  change ((Reading.one Q zeroRecord).value w : ℂ) * value (orderedSteps 0 s U) (fun _ => 1) 0 w =
    ((∏ i, (U i).value (move (Pi.single 0 (s i)) w) : ℝ) : ℂ)
  have hone : (Reading.one Q zeroRecord).value w = 1 := rfl
  rw [hone,Complex.ofReal_one,one_mul,value_orderedSteps,Complex.ofReal_prod]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
