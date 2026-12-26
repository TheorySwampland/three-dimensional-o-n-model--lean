module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage.Decision

/-! The first scan depends on the first row of the random tape alone.
The current pendant has not been read, and the retained set is exactly
the lower tail of its quadratic prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise Finset
open scoped Classical

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T (R+1))

theorem path_first (f : (T → Bool) → ℝ) :
    (∑ ω : Tape T (R+1), pathMass P.p ω * f (ω 0)) =
      ∑ v, coin (P.p 0) v * f v := by
  rw [← (Fin.consEquiv fun _ => T → Bool).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  let q := fun i : Fin R => P.p i.succ
  have he (τ : Tape T R) :
      pathMass P.p (Fin.cons v τ) = coin (P.p 0) v * pathMass q τ := by
    rw [pathMass, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, pathMass, q]
  change (∑ τ : Tape T R, pathMass P.p (Fin.cons v τ) * f v) = _
  simp only [he, ← sum_mul, ← mul_sum, sum_pathMass, mul_one]

def record (x : T) (w : T → Bool) :=
  pre hab H P (fun _ => w) (P.atSite 0 x)

theorem enter_zero (x : T) (ω : Tape T (R+1)) (σ : Vertex T → Spin N) :
    enter hab H P ω σ (P.atSite 0 x) :=
  (enter_iff hab H P ω σ 0 x).mpr fun i hi => False.elim ((not_lt_of_ge (Fin.zero_le i)) hi)

theorem record_reads (hH : Continuous H) (x : T) : Reads a b (record hab H P x) := by
  intro w
  refine ⟨adapted_pre hab H P _ _, levels_pre hab H P _ _ hH, fun σ => ?_⟩
  have he : (fun y => decide (∃ r ≤ stage (P.atSite 0 x), (fun _ : Fin (R+1) => w) r y = true)) = w := by
    funext y
    simp
  conv_rhs => rw [← he]
  exact read_subset hab H P _ σ _

theorem record_unread (x : T) (w : T → Bool) (σ : Vertex T → Spin N) :
    .inr x ∉ record hab H P x w σ := by
  have h := Scan.pending hab H P (fun _ => w) σ (enter_zero hab H P x _ σ)
  rw [Plan.site_atSite] at h
  exact h

theorem record_eq (x : T) (ω : Tape T (R+1)) (σ : Vertex T → Spin N) :
    pre hab H P ω (P.atSite 0 x) σ = record hab H P x (ω 0) σ := by
  have he (j) (hj : j < P.atSite 0 x) : P.bit ω j = P.bit (fun _ => ω 0) j := by
    have hj' := stage_le hj
    rw [stage_atSite] at hj'
    rw [Plan.bit, le_antisymm hj' (Fin.zero_le _), Plan.bit]
  exact (earlier hab H P ω σ (fun _ => ω 0) σ _ he (fun _ _ => rfl)).1.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
