module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Rise

/-! Three charges for the stopped column. Their common bound is used both for the interior
threshold and for the change of a bounded observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V}

namespace Column

variable (B : Column S V) (P : Panel B.site m J Λ ι) (I : Option (Set V))

local notation "c" => weight B.site m J Λ I

variable (τ : ℝ) (a : Record K → ℝ)

/-- The strength of the rising part in the square function. -/
def strength (u τ : ℝ) := 9/2 * (16 * Real.exp 1 * (4*τ) * u^2)

/-- What remains to be paid after raising the noise and extracting the fixed segments. -/
structure Meter : Prop where
  count : ∀ x, Endpoint.count B.site x K ≤ m
  order : J ≤ 2*m
  pos : 0 ≤ τ
  gain : ∀ k ξ, B.γ k ξ ^ 2 ≤ τ/m
  trail : ∀ ξ, ∀ k ≤ K, ‖Report.partialSum (B.trail c) k ξ‖ ≤ a ξ
  segment : ∀ ξ, ∑ i, ‖P.project i (∑ k : Fin K with P.lo i ≤ k.val ∧ k.val < P.hi i,
    B.trail c k ξ)‖ ^ 2 ≤ a ξ ^ 2
  change : ∀ ξ, ∑ i, ‖P.project i (B.path c (P.hi i) ξ - B.path c (P.lo i) ξ)‖ ^ 2 ≤ a ξ ^ 2
  low : ∀ ξ, 9/2 * B.lowPart c ξ + (∑ k ∈ P.edge, ‖B.noise c k ξ‖ ^ 2) ≤ a ξ ^ 2

variable {B P I τ a}

omit [DecidableEq V] [Fintype V] in
theorem increment (B : Column S V) (w : Cell J K V → ℝ)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ K) (ξ : Record K) :
    (∑ i : Fin K with j ≤ i.val ∧ i.val < k, (B.noise w i ξ + B.trail w i ξ)) =
      B.path w k ξ - B.path w j ξ := by
  have h (f : Fin K → Record K → EuclideanSpace ℝ (Cell J K V)) :
      (∑ i : Fin K with j ≤ i.val ∧ i.val < k, f i ξ) =
      Report.partialSum f k ξ - Report.partialSum f j ξ := by
    rw [eq_sub_iff_add_eq,Report.partialSum,Report.partialSum,
      ← sum_union (by
        rw [disjoint_left]
        intro i hi hi'
        exact (not_lt.mpr (mem_filter.mp hi).2.1) (mem_filter.mp hi').2)]
    refine sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    simp only [mem_union,mem_filter,mem_univ,true_and]
    omega
  rw [sum_add_distrib,h,h,B.path_eq _ _ hk,B.path_eq _ _ (hjk.trans hk)]
  abel

namespace Meter

variable (h : B.Meter P I τ a)
include h

theorem nonneg (ξ : Record K) : 0 ≤ a ξ :=
  (norm_nonneg _).trans (h.trail ξ 0 (Nat.zero_le K))

theorem pieces (ξ : Record K) :
    ∑ i, ‖P.project i (∑ k : Fin K with P.lo i ≤ k.val ∧ k.val < P.hi i,
      (B.noise c k ξ + B.trail c k ξ))‖ ^ 2 ≤ a ξ ^ 2 := by
  simp only [B.increment c (P.bounds _).1 (P.bounds _).2]
  exact h.change ξ

theorem noise_le (ξ : Record K) :
    (∑ k, ‖B.noise c k ξ‖ ^ 2) ≤ strength Λ.v τ * ‖B.path c K ξ‖ ^ 2 +
      4 * P.pieces (B.noise c) ξ + a ξ ^ 2 := by
  refine (B.rise P h.count h.order h.pos h.gain I ξ).trans ?_
  dsimp only [strength]
  linarith only [h.low ξ]

end Meter

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
