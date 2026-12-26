module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Layout

/-! Restriction of the cap to the reports of an arbitrary subinterval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v}

open Schatten (live)

variable {act : ℕ → Record K → Prop} {δ D : ℝ}

/-- The conditions needed at the common stop on each live report. -/
structure Safe (E : Setup 𝒯 g m v) (act : ℕ → Record K → Prop) (δ D : ℝ) : Prop where
  half : ∀ k ξ, live act k ξ → 1/2 ≤ P.cond (signal i j _) ν.toMeasure k (g K) ξ
  low : ∀ k ξ, live act k ξ → Current P k (center P (signal i j _) ν.toMeasure (g K) k ξ)
    (scaled i j ν R (slab s w R)) δ
  fixed : ∀ k ξ, live act k ξ → Control.fixed 𝒯 k ξ
  fence : ∀ k ξ, live act k ξ → Fence 𝒯 E.keep E.reg D v k ξ

/-- The coordinate maps of the cap's row family. -/
def matrix (A : ℝ) (L R : ℕ) (v : ℝ) {V : Finset Site} (p : ℤ) (e : Fin r) (B : Set ↥V)
    (F : Entry ↥V → Entry ↥V → ℝ) :=
  groupMatrix (fun x : Tables V A R p e B => groupHeight A L R v x.val)
    (fun x => (⟨r,x.val⟩ : Entry ↥V)) F

theorem matrix_pos (A : ℝ) (L R : ℕ) (v : ℝ) {V : Finset Site} (p : ℤ) (e : Fin r)
    (B : Set ↥V) (F : Entry ↥V → Entry ↥V → ℝ) (h : Schatten.Kernel F) :
    (matrix A L R v p e B F).PosSemidef := groupMatrix_pos _ _ h

theorem Safe.shelter (h : E.Safe act δ D) (b : ι)
    (e : Fin (𝒯.order b)) (t : ℤ) {z : ℝ} (hz : 1/R ≤ z) (hz' : z ≤ 1)
    {l q : ℕ} (hl : (𝒯.start b).val ≤ l) (hq : q ≤ (𝒯.stop b).val)
    (k : ℕ) (ξ : Record K) (hk : live act k ξ) :
    let B := band (slab s w R) t z R
    let M := matrix A L R v (𝒯.mirror b) e B
    let Y := Tables (slab s w R) A R (𝒯.mirror b) e B
    let β := roof D (𝒯.order b) z
    (∃ U : Matrix Y Y ℝ, U.PosSemidef ∧ norm (7/2) U ≤ β ∧
      ∀ j ≤ k, l ≤ j → j ≤ q → Below (M (E.board.G j ξ)) U) ∧
    ∀ F : Finset ℕ, (∀ j ∈ F, j < k ∧ l ≤ j ∧ j ≤ q) →
      norm (7/2) (∑ j ∈ F, M (E.board.loss j ξ)) ≤ β := by
  intro B M Y β
  obtain ⟨⟨U,hU,h₁,h₂⟩,h₃⟩ := h.fence k ξ hk b e t z hz hz'
  refine ⟨⟨U,hU,h₁,fun j hj hj' hj'' => ?_⟩,fun F hF => ?_⟩
  · have hu := hj''.trans hq
    exact h₂ ⟨j,hu.trans_lt (𝒯.stop b).isLt⟩ (le_min hj (hu.trans (Nat.le_succ _)))
      (hl.trans hj') hu
  let T := (range K).filter fun j =>
    j < min k ((𝒯.stop b).val+1) ∧ (𝒯.start b).val ≤ j ∧ j ≤ (𝒯.stop b).val
  have ht : F ⊆ T := by
    intro j hj
    obtain ⟨h₄,h₅,h₆⟩ := hF j hj
    have hu := h₆.trans hq
    exact mem_filter.mpr ⟨mem_range.mpr (hu.trans_lt (𝒯.stop b).isLt),
      lt_min h₄ (Nat.lt_succ_of_le hu),hl.trans h₅,hu⟩
  have hp (j : ℕ) : (M (E.board.loss j ξ)).PosSemidef :=
    matrix_pos _ _ _ _ _ _ _ _ (E.board.loss_kernel j ξ)
  refine (Schatten.norm_mono (by norm_num) (posSemidef_sum _ fun j _ => hp j)
    (Cap.sum_below (B := fun j => M (E.board.loss j ξ)) ht (fun j _ => hp j)
      (fun _ _ => Below.refl _))).trans ?_
  unfold T
  rw [sum_filter,Finset.sum_range]
  refine le_trans (le_of_eq ?_) h₃
  refine congrArg (norm (7/2)) (sum_congr rfl fun j _ => ?_)
  rw [Board.loss,dite_eq_left j.isLt]
  rfl

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
