module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Contract

/-! The whole sheet of homogeneous responses to the additional signal, including
the independent endpoints, charged to its predictable energy. See positive/change.md (5),
positive/single.md (4) and onset/jump.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ d R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {v : Fin K → Record K → Ω → ℝ}

/-- The stopped response of one homogeneous degree to the extra signal. -/
def shifted (S : Low.Stop T) (Q : V → Ω → ℝ) (v : Fin K → Record K → Ω → ℝ)
    (d : ℕ) (ξ : Record K) (j : Fin K) (x : Fin d → V) : ℝ :=
  Low.upTo (S.time ξ) j (Pair.atom d (T.responses Q j ξ (v j ξ)) x)

theorem shifted_live {ξ : Record K} {j : Fin K} (hl : j.val < S.time ξ) (Q : V → Ω → ℝ) :
    shifted S Q v d ξ j = Pair.atom d (T.responses Q j ξ (v j ξ)) :=
  funext fun _ => Low.upTo_of_lt hl _

theorem shifted_dead {ξ : Record K} {j : Fin K} (hl : ¬j.val < S.time ξ) (Q : V → Ω → ℝ) :
    shifted S Q v d ξ j = 0 := funext fun _ => Low.upTo_of_ge hl _

theorem marked_shifted [DecidableEq V] [NeZero d] (hd : d ≤ 3) {Q : V → Ω → ℝ}
    (hQ : ∀ x, Walk.Tame μ (Q x)) (hv : ∀ j ξ, Walk.Tame μ (v j ξ))
    (site : Fin K → V) (m : ℕ) (ξ : Record K) :
    Lift.MarkedColumns fun I => Lift.sheet site m I (shifted S Q v d ξ) := by
  refine Lift.marked_sheet site m fun j x a => ?_
  by_cases hj : j.val < S.time ξ
  · rw [shifted_live hj,Walk.atom_single hd (S.good ξ j hj).1 hQ (hv j ξ),
      Walk.atom_single hd (S.good ξ j hj).1 hQ (hv j ξ),T.single_perm]
  · rw [shifted_dead hj]; rfl

variable {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ}
  {site : Fin K → ↥(slab s w R)} {Λ : Scale ↥(slab s w R)} {p δ B C E : ℝ}

theorem shifted_norm [NeZero d] (hd : d ≤ 3) (hr : Layout Λ J ℓ δ)
    (hv : ∀ j ξ, Walk.Tame μ (v j ξ)) {ξ : Record K} {a : Mark R → ℝ}
    (h : ∀ j : Fin K, j.val < S.time ξ → Snapshot T Q site m J Λ j ξ δ C a)
    (hE : 0 ≤ E)
    (he : ∑ j : Fin K with j.val < S.time ξ, T.mean j.val ξ (fun ω => v j ξ ω^2) ≤ E^2)
    (I : Mark R) (ha : 0 ≤ a I) :
    norm 2 (Lift.sheet site m (I.label s w) (shifted S Q v d ξ)) ≤ 3*E*a I := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [norm_two_sq]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (sq_nonneg (3*a I))).trans_eq
    (by ring : (3*a I)^2 * E^2 = (3*E*a I)^2))
  rw [sum_filter,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j.val < S.time ξ
  · let e := T.mean j.val ξ fun ω => v j ξ ω ^ 2
    have he₀ : 0 ≤ e := T.mean_nonneg fun _ => sq_nonneg _
    have h₁ := pow_le_pow_left₀ (norm_nonneg _ _)
      ((h j hj).tagged hr hd (hv j ξ) (Real.sqrt_nonneg e) (Real.sq_sqrt he₀).ge I) 2
    rw [norm_two_sq,Fintype.sum_unique] at h₁
    rw [ite_eq_left hj]
    simp only [Lift.sheet,of_apply,shifted_live hj]
    refine h₁.trans (le_of_eq ?_)
    change _ = (3*a I)^2 * e
    rw [mul_pow,mul_pow,Real.sq_sqrt he₀]
    ring
  · simp [Lift.sheet,shifted_dead hj,Lift.tagged,Lift.kernel,hj]

theorem Majorants.shifted [NeZero d] (h : Majorants S Q site m J Λ p δ B C)
    (hr : Layout Λ J ℓ δ) (hd : d ≤ 3) (hQ : ∀ x, Walk.Tame μ (Q x))
    (hv : ∀ j ξ, Walk.Tame μ (v j ξ)) (hp : 0 < p) (hE : 0 ≤ E)
    (he : ∀ ξ, ∑ j : Fin K with j.val < S.time ξ, T.mean j.val ξ (fun ω => v j ξ ω^2) ≤ E^2)
    (I : Mark R) :
    One S.chance.tree p δ B (3*E*C) I (fun ξ =>
      norm 2 (Lift.sheet site m (I.label s w) (Joint.shifted S Q v d ξ))) := by
  obtain ⟨a,ha,_,hs⟩ := h.snapshot hQ
  exact ((ha I).scale hp (by positivity : 0 ≤ 3*E)).le hp.le (fun _ => norm_nonneg _ _)
    fun ξ => shifted_norm hd hr hv (hs ξ) hE (he ξ) I ((ha I).nonneg ξ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
