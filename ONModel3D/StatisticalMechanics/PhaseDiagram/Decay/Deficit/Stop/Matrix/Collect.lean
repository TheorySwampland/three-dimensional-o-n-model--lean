module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Climb

/-! Collect the moment estimates on the disjoint union of tests and subintervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

variable {p δ B X ζ C₀ l e : ℝ} {b : Mode} {I I' : Mark R}
  {g : Fin K → Record K → ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The estimate for a pair of labels, before substituting the total cost of the cover. -/
theorem Controlled.collect (h : P.Controlled S act p δ B ζ C₀ X b)
    (hm : ∀ x, count P.site x K ≤ P.m) (hJ : J ≤ 2*P.m) (hl : 0 ≤ l)
    (hg : ∀ k ξ, 0 ≤ g k ξ ∧ g k ξ ^ 2 ≤ l/P.m)
    (he : LowerBound S P.Q P.site P.m J P.Λ g p δ B e)
    {Q : ι → Fin K × Cell J K ↥(slab s w R) → Prop} (hc : P.Covers I Q)
    {a : ι → ℝ} (ht : ∀ u, S.chance.tree.moment (b.order p) (P.portion S I I' (Q u)) ≤
      a u * b.size δ B I I') :
    S.chance.tree.moment (b.order p) (fun ξ => P.stack I I' (S.time ξ) ξ) ≤
      (speed l * P.Λ.v * X + e + ∑ u, a u) * b.size δ B I I' := by
  let T := S.chance.tree
  let F := fun ξ => norm 4 (P.rectangle act I I' ξ K)
  let G := stackFee S P.site P.m J P.Λ I I' (P.lower g)
  let W := fun u => P.portion S I I' (Q u)
  have hq := b.lower h.hp
  have h₀ := speed_nonneg l
  have h₁ : 0 ≤ speed l * P.Λ.v := mul_nonneg h₀ P.Λ.v_pos.le
  have h₂ := moment_le (T := T) (zero_le_one.trans hq) (fun _ => Schatten.norm_nonneg _ _)
    (climb h.stop hm hJ hl hg I I' hc)
  have h₃ := T.moment_add_le hq (fun ξ => speed l * P.Λ.v * F ξ + G ξ) (fun ξ => ∑ u, W u ξ)
  have h₄ := T.moment_add_le hq (fun ξ => speed l * P.Λ.v * F ξ) G
  rw [T.moment_smul (zero_lt_one.trans_le hq),abs_of_nonneg h₁] at h₄
  have h₅ := h₄.trans (add_le_add (mul_le_mul_of_nonneg_left (h.frame.final_norm h.hp I I') h₁)
    (b.of_two (he I I')))
  have h₆ := (T.moment_sum_le hq univ W).trans (sum_le_sum (fun u _ => ht u))
  rw [← sum_mul] at h₆
  exact ((h₂.trans h₃).trans (add_le_add h₅ h₆)).trans_eq (by ring)

theorem Segment.Covers.moment {Y : Type} [Fintype Y] [DecidableEq Y] {β x : ℝ}
    {U : Segment P act I β Y} {D : Set (Walk.Entry ↥(slab s w R))} (h : U.Covers D)
    (hs : AtStop (P := P) S act) {q : ℝ} (hq : 0 < q)
    (ht : S.chance.tree.moment q (fun ξ => norm 4 (U.noise I' ξ)) ≤ x) :
    S.chance.tree.moment q (P.portion S I I' (select D U.start U.stop)) ≤ 2*x := by
  have h₁ := moment_le (T := S.chance.tree) hq.le
    (fun _ => Schatten.norm_nonneg _ _) (h.restore hs I')
  rw [S.chance.tree.moment_smul hq,abs_of_pos zero_lt_two] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left ht zero_le_two)

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
