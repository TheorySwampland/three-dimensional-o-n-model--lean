module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Step

/-! Keeping the conditional mean on the event of a postponed decision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate Stage Precise LeeYang PhaseDiagram MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {a b c : Fin N} {β u s h : ℝ} {k R : ℕ}

variable {T : Type} [Fintype T] [DecidableEq T]
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (hH : Continuous H)
open scoped Classical

include hH

theorem mean_test (ω : Tape T R) (j : Slot T R) (x : T)
    (w : (Vertex T → Spin N) → Prop) [DecidablePred w] (hw : MeasurableSet {σ | w σ})
    (hc : ∀ σ τ, (∀ z ∈ pre hab H P ω j σ, spinProj a b (σ z) = spinProj a b (τ z)) →
      (w τ ↔ w σ)) :
    mean H (fun σ => if w σ then
      look hab H (fun η => (η (.inr x)).val a) (pre hab H P ω j σ) σ else 0) =
    mean H (fun σ => if w σ then (σ (.inr x)).val a else 0) := by
  have hg : Measurable fun σ => if w σ then (1:ℝ) else 0 :=
    Measurable.ite hw measurable_const measurable_const
  have hl := Record.mean_adapted_look hab hH
    (Variance.continuous_coordinate (Sum.inr x : Vertex T) a)
    (adapted_pre hab H P ω j) (levels_pre hab H P ω j hH)
    (G := fun σ => if w σ then (1:ℝ) else 0)
    (fun σ τ hs => by simp only [hc σ τ hs]) hg (M := 1) (fun σ => by split <;> norm_num)
  simp only [ite_mul,one_mul,zero_mul] at hl
  exact hl

theorem mean_pending (ω : Tape T R) (x : T) (i : Fin R) :
    mean H (Stage.pending hab H P i x ω) =
    mean H (fun σ => if enter hab H P ω σ (P.atSite i x) ∧
      ¬accept hab H P ω σ (P.atSite i x) then (σ (.inr x)).val a else 0) := by
  refine mean_test hab H P hH ω (P.atSite i x) x
    (fun σ => enter hab H P ω σ (P.atSite i x) ∧ ¬accept hab H P ω σ (P.atSite i x))
    ((measurableSet_enter hab H P ω (P.atSite i x) hH).inter
      (measurableSet_accept hab H P ω (P.atSite i x) hH).compl) ?_
  intro σ τ hs
  have he := earlier hab H P ω σ ω τ (P.atSite i x) (fun _ _ => rfl) hs
  exact and_congr he.2.1 (not_congr he.2.2)

theorem entry_eq (i j : Fin R) (h : i.val + 1 = j.val) :
    avg H P (fun x ω σ => entrance hab H P j x ω σ * X hab H P j x ω σ) =
      avg H P (Stage.pending hab H P i) := by
  unfold avg
  refine congrArg ((Fintype.card T : ℝ)⁻¹ * ·) <| Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun ω _ => congrArg (pathMass P.p ω * ·) ?_
  have he := mean_test hab H P hH ω (P.atSite j x) x (fun σ => enter hab H P ω σ (P.atSite j x))
    (measurableSet_enter hab H P ω (P.atSite j x) hH)
    fun σ τ hs => (earlier hab H P ω σ ω τ _ (fun _ _ => rfl) hs).2.1
  rw [mean_pending hab H P hH]
  simp only [entrance,X,ite_mul,one_mul,zero_mul]
  rw [he]
  simp_rw [enter_next hab H P i j h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
