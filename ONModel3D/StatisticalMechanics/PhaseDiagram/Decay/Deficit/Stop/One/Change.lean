module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Moment

/-! The maximal change of a column, keeping the strength of the derivative term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}

namespace Column

variable (B : Column S V) (P : Panel B.site m J Λ ι) (I : Option (Set V))

local notation "c" => weight B.site m J Λ I

/-- Maximal change from the initial column. -/
def distance (w : Cell J K V → ℝ) (ξ : Record K) : ℝ :=
  univ.sup' univ_nonempty fun k : Fin (K+1) => ‖B.path w k.val ξ - B.path w 0 ξ‖

omit [DecidableEq V] in
theorem le_distance (w : Cell J K V → ℝ) (ξ : Record K) {k : ℕ} (hk : k ≤ K) :
    ‖B.path w k ξ - B.path w 0 ξ‖ ≤ B.distance w ξ :=
  le_sup' (fun i : Fin (K+1) => ‖B.path w i.val ξ - B.path w 0 ξ‖)
    (mem_univ (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (K+1)))

omit [DecidableEq V] in
theorem distance_nonneg (w : Cell J K V → ℝ) (ξ : Record K) : 0 ≤ B.distance w ξ :=
  (norm_nonneg _).trans (B.le_distance w ξ le_rfl)

omit [DecidableEq V] in
theorem distance_le (w : Cell J K V → ℝ) (ξ : Record K) : ∃ k ≤ K,
    B.distance w ξ ≤ ‖Report.partialSum (B.noise w) k ξ + Report.partialSum (B.trail w) k ξ‖ := by
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i : Fin (K+1) => ‖B.path w i.val ξ - B.path w 0 ξ‖)
  refine ⟨k.val,Nat.le_of_lt_succ k.isLt,?_⟩
  rw [distance,hk,B.path_eq _ _ (Nat.le_of_lt_succ k.isLt),add_sub_cancel_left]

theorem square (t : Schatten.Tree (Record K)) (X : Record K → ℝ) :
    t.moment 2 X ^ (2:ℝ) = t.mean (fun ξ => X ξ ^ 2) := by
  rw [t.moment_rpow (by norm_num)]
  simp only [Real.rpow_two,sq_abs]

/-- The initial column is absent on the right except for the contribution of the peak. -/
theorem distance_estimate : ∃ C > 0,
    ∀ {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
      {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
      {Λ : Scale V} {τ : ℝ} {B : Column S V} {P : Panel B.site m J Λ ι} {I : Option (Set V)}
      {a : Record K → ℝ}, B.Meter P I τ a →
      let w := weight B.site m J Λ I
      let t := S.chance.tree
      t.mean (fun ξ => B.distance w ξ ^ 2) ≤ C *
        (strength Λ.v τ * t.mean (fun ξ => B.peak w ξ ^ 2) + 3 * t.mean (fun ξ => a ξ ^ 2)) := by
  obtain ⟨C,hC,h₀⟩ := Report.change_le (le_refl (2:ℝ))
  refine ⟨C,hC,?_⟩
  intro Ω V ι _ μ J K m T S _ _ _ Λ τ B P I a h w t
  have hτ := h.pos
  have hp : 0 ≤ strength Λ.v τ := by unfold strength; positivity
  have h₁ := h₀ K _ ι t.weight (B.noise w) (B.trail w) P.lo P.hi P.project
    (fun ξ => Real.sqrt (strength Λ.v τ) * B.peak w ξ) a a a (fun ξ => (t.pos ξ).le)
    (B.difference w) (fun ξ => mul_nonneg (Real.sqrt_nonneg _) (B.peak_nonneg w ξ))
    h.nonneg h.nonneg h.nonneg h.trail h.pieces h.segment (h.push (Real.sq_sqrt hp).ge)
    (B.distance w) (B.distance_nonneg w) (B.distance_le w)
  simp only [Real.rpow_two,mul_pow,Real.sq_sqrt hp] at h₁
  refine h₁.trans_eq ?_
  simp only [Schatten.Tree.mean,mul_add,sum_add_distrib]
  rw [show (∑ ξ, t.weight ξ * (strength Λ.v τ * B.peak w ξ ^ 2)) =
      strength Λ.v τ * ∑ ξ, t.weight ξ * B.peak w ξ ^ 2 by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  ring

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
