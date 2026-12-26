module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Heat

/-! The step equation and its stopped prefixes on the common report tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

/-- The actual chance tree uses the same live prefix as the controller. -/
structure AtStop (S : Low.Stop P.T) (act : ℕ → Record K → Prop) : Prop where
  known : ∀ k, Known k (act k)
  time : ∀ ξ, S.time ξ = Schatten.clock act K ξ

theorem AtStop.live_iff (h : AtStop (P := P) S act) (k : ℕ) (hk : k < K) (ξ : Record K) :
    k < S.time ξ ↔ live act k ξ := by rw [h.time,clock_lt_iff,and_iff_right hk]

theorem AtStop.known_act (h : AtStop (P := P) S act) (k : ℕ) (_ : k ≤ K) :
    S.chance.tree.Known k (act k) := h.known k

theorem AtStop.on (h : AtStop (P := P) S act) (ξ : Record K) {k : ℕ} (hk : k ≤ K) :
    Schatten.clock act k ξ = min k (S.time ξ) := by rw [h.time,clock_eq_min hk]

def F (P : Board μ s w R K J) (S : Low.Stop P.T) (k : ℕ) (ξ : Record K) :=
  if hk : k < K then P.T.rest P.Q (S.chance.noise k ξ) ⟨k,hk⟩ ξ else 0

theorem F_eq (P : Board μ s w R K J) (S : Low.Stop P.T) (k : Fin K) (ξ : Record K) :
    P.F S k ξ = P.T.rest P.Q (S.chance.noise k ξ) k ξ := by rw [F,dite_eq_left k.isLt]

theorem F_symm {k : ℕ} {ξ : Record K} (hk : k < S.time ξ) (x y) : P.F S k ξ x y = P.F S k ξ y x := by
  let j : Fin K := ⟨k,hk.trans_le (S.le ξ)⟩
  change P.F S j ξ x y = P.F S j ξ y x
  rw [F_eq,Walk.rest,Walk.rest,(P.T.kernel_pair P.tame (j.val+1) ξ).1 x y,
    (P.T.kernel_pair P.tame j.val ξ).1 x y,
    P.T.heat_symm _ _ _ x y,(P.T.kernel_loss P.tame j ξ).1 x y]

theorem step (P : Board μ s w R K J) (S : Low.Stop P.T) (k : ℕ) (hk : k < K) (ξ : Record K) (x y) :
    P.G (k+1) ξ x y - P.G k ξ x y =
      S.chance.noise k ξ * P.H k ξ x y + P.F S k ξ x y - P.loss k ξ x y := by
  rw [H,F,loss,dite_eq_left hk,dite_eq_left hk,dite_eq_left hk]
  exact P.T.pair_step _ _ ⟨k,hk⟩ _ _ _

theorem AtStop.stack_eq (h : AtStop (P := P) S act) (I I' : Mark R) (ξ : Record K) :
    Schatten.stack K (fun k => raise Report.final (P.coeff I) (P.coeff I') Report.table k
      (held (live act) P.H k ξ)) = P.noise I I' (S.time ξ) ξ := by
  ext ⟨k,a⟩ b
  simp only [Schatten.stack,Matrix.of_apply,noise,noiseMatrix]
  split_ifs with hk
  · rw [Schatten.held_on ((h.live_iff k k.isLt ξ).mp hk),H,dite_eq_left k.isLt]
    rfl
  · rw [Schatten.held_off (mt (h.live_iff k k.isLt ξ).mpr hk)]
    rfl

theorem AtStop.waste_eq (h : AtStop (P := P) S act) (I : Mark R) (ξ : Record K) :
    √(norm 4 (∑ k ∈ range K, lift Report.final (P.coeff I) Report.table k
      (held (live act) P.loss k ξ))) = P.waste I (S.time ξ) ξ := by
  change √(norm 4 (∑ k ∈ range K, raise Report.final (P.coeff I) (P.coeff I) Report.table k
      (held (live act) P.loss k ξ))) = _
  rw [Schatten.sum_raise_held h.live_iff _ _ _ _ _ _ le_rfl,min_eq_right (S.le ξ)]
  rfl

theorem AtStop.frozen_eq (h : AtStop (P := P) S act) (I : Mark R) (ξ : Record K)
    {k : ℕ} (hk : k ≤ S.time ξ) :
    frozen Report.final (P.coeff I) Report.table (fun j => halted act P.G j ξ) k =
      frozen Report.final (P.coeff I) Report.table (fun j => P.G j ξ) k := by
  ext a b
  have h₁ : min k (min (Report.final a) (Report.final b)) ≤ S.time ξ :=
    (min_le_left _ _).trans hk
  simp only [frozen,of_apply,halted,h.on ξ (h₁.trans (S.le ξ)),min_eq_left h₁]

theorem AtStop.last (h : AtStop (P := P) S act) (I : Mark R) (ξ : Record K)
    {k : ℕ} (hl : S.time ξ ≤ k) (hk : k ≤ K) :
    cut Report.final k (frozen Report.final (P.coeff I) Report.table
      (fun j => halted act P.G j ξ) k) = cut Report.final k (P.current I ξ (S.time ξ)) := by
  ext a b
  by_cases ha : k ≤ Report.final a
  · by_cases hb : k ≤ Report.final b
    · have h₁ := le_min ha hb
      simp only [cut,frozen,current,of_apply,ha,hb,hl.trans ha,hl.trans hb,
        min_eq_left h₁,min_eq_left (hl.trans h₁),halted,h.on ξ hk,min_eq_right hl,
        and_self,ite_true]
    · simp [cut,hb]
  · simp [cut,ha]

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
