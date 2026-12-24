module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Ordinary
import Mathlib.Tactic.Abel

/-! The reversed term in Ginibre's inequality is controlled by
exchanging the new positive leg against all the old negative legs.
The term paired inside the new dipole keeps exactly its original
coefficient. Only the terms crossing to an old leg need an error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm
open XY (evaluation)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem site_ginibre (hν : IsFreeBoundaryState β ν)
    (x y : Site) (p n : List Site) :
    2 * atSites ν 1 p n * twoPoint ν (x-y) ≤
      atSites ν 1 (x::p) (y::n) + atSites ν 1 (y::p) (x::n) := by
  simp only [atSites, one_mul, labels_cons, ← corr_dipole hν]
  refine (corr_ginibre hν _ _).trans_eq ?_
  congr 2 <;> apply Additive.ofMul.injective <;> simp only [ofMul_div,ofMul_mul] <;> abel

theorem reading_ginibre (hν : IsFreeBoundaryState β ν)
    (s : ℕ) (a b : Slot) (P N : List Slot) :
    2 * reading ν s 1 P N * reading ν s 1 [a] [b] ≤
      reading ν s 1 (a::P) (b::N) + reading ν s 1 (b::P) (a::N) := by
  have h := avg_mono (s := s) (a := a) fun x =>
    avg_mono (s := s) (a := b) fun y =>
      sample_mono (s := s) (P := P) fun p =>
        sample_mono (s := s) (P := N) fun n => site_ginibre hν x y p n
  simp only [sample_add, sample_mul, mul_sample, avg_add, mul_avg] at h
  rw [reading_pair hν]
  refine h.trans_eq ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [reading, sample_cons, avg_sample, atSites]
  · rw [avg_comm]
    simp only [reading, sample_cons, avg_sample, atSites]

theorem reading_lower (hν : IsFreeBoundaryState β ν)
    (s : ℕ) (a b : Slot) (P N : List Slot) :
    reading ν s 1 P N * reading ν s 1 [a] [b] ≤
      reading ν s 1 (a::P) (b::N) + cut N (fun c Q =>
        reading ν s 1 P (a::Q) * reading ν s 1 [b] [c]) := by
  have h := reading_ginibre hν s a b P N
  have hr := reading_exchange hν s b P (a::N)
  rw [cut_cons, reading_flip ν s 1 [b] [a], inv_one] at hr
  linarith only [h, hr]

theorem lower_step (hν : IsFreeBoundaryState β ν) {s : ℕ} {T d : ℝ}
    (ht : 0 ≤ T) (a b : Slot) (P N : List Slot)
    (hl : P.length = N.length)
    (hp : ∀ u ∈ P, ∀ v ∈ a::N, reading ν s 1 [u] [v] ≤ T)
    (hc : ∀ c ∈ N, reading ν s 1 [b] [c] ≤ d) :
    reading ν s 1 P N * reading ν s 1 [a] [b] ≤
      reading ν s 1 (a::P) (b::N) +
        N.length * (N.length.factorial * T ^ N.length * d) := by
  refine (reading_lower hν s a b P N).trans (by
    apply add_le_add le_rfl
    apply cut_bound
    intro c Q h
    have ht' : P.length = (a::Q).length := hl.trans h.length_eq
    have ho := ordinary_of_pairs (s := s) hν ht (P := P) (N := a::Q) (by
      intro u hu v hv
      apply hp u hu
      rcases List.mem_cons.mp hv with rfl|h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.mem_iff.mpr (List.mem_cons_of_mem _ h'))) ht'
    rw [hl] at ho
    exact mul_le_mul ho (hc c (h.mem_iff.mpr List.mem_cons_self))
      (reading_nonneg hν _ _ _ _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
