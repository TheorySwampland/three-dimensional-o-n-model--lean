module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Common
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Static

/-! The diagonal blocks, loss and stacked noise of a system with fixed endpoint weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

/-- Data fixed before selecting the stopping rule. -/
structure Board {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (s w : ℝ) (R K J : ℕ) where
  T : Walk μ K
  Q : ↥(slab s w R) → Ω → ℝ
  tame : ∀ a, Walk.Tame μ (Q a)
  site : Fin K → ↥(slab s w R)
  m : ℕ
  Λ : Ladder.Insert.Scale ↥(slab s w R)

namespace Board

variable (P : Board μ s w R K J)

def coeff (I : Mark R) : Cell J K ↥(slab s w R) → ℝ :=
  labelWeight P.site P.m P.Λ.A P.Λ.L P.Λ.T P.Λ.height P.Λ.v (I.label s w)

abbrev G := P.T.pairTable P.Q

def H (k : ℕ) (ξ : Record K) :=
  if h : k < K then P.T.heat P.Q ⟨k,h⟩ ξ else 0

def loss (k : ℕ) (ξ : Record K) :=
  if h : k < K then P.T.lossTable P.Q ⟨k,h⟩ ξ else 0

theorem kernel (k : ℕ) (ξ : Record K) : Kernel (P.G k ξ) := P.T.kernel_pair P.tame _ _

theorem loss_kernel (k : ℕ) (ξ : Record K) : Kernel (P.loss k ξ) := by
  unfold loss
  split
  exacts [P.T.kernel_loss P.tame _ _,Kernel.zero]

theorem H_symm (k : ℕ) (ξ : Record K) (x y) : P.H k ξ x y = P.H k ξ y x := by
  unfold H
  split
  exacts [P.T.heat_symm P.Q _ _ _ _,rfl]

theorem known_H (k : ℕ) (hk : k < K) : Known k (P.H k) := fun ξ η h => by
  rw [H,H,dite_eq_left hk,dite_eq_left hk]
  exact P.T.known_heat P.Q ⟨k,hk⟩ ξ η h

theorem known_loss (k : ℕ) : Known (k+1) (P.loss k) := fun ξ η h => by
  unfold loss
  split
  next hk => exact P.T.known_loss P.Q ⟨k,hk⟩ ξ η h
  next => rfl

def current (I : Mark R) (ξ : Record K) (k : ℕ) :=
  cut Report.final k (frozen Report.final (P.coeff I) Report.table (fun j => P.G j ξ) k)

theorem current_pos (I : Mark R) (ξ : Record K) (k : ℕ) : (P.current I ξ k).PosSemidef :=
  Schatten.frozen_cut_pos (fun j => P.kernel j ξ) k

def waste (I : Mark R) (k : ℕ) (ξ : Record K) : ℝ :=
  √(norm 4 (∑ j ∈ range k, lift Report.final (P.coeff I) Report.table j (P.loss j ξ)))

def stack (I I' : Mark R) (k : ℕ) (ξ : Record K) : ℝ :=
  norm 4 (noiseMatrix (J := J) P.site P.m P.Λ.A P.Λ.L P.Λ.T P.Λ.height P.Λ.v
    (I.label s w) (I'.label s w) (fun j => if j.val < k then P.T.heat P.Q j ξ else 0))

/-- Only the unmarked diagonal uses an initial allowance. -/
def charge (a : ℝ) (I : Mark R) (k : ℕ) (ξ : Record K) : ℝ :=
  max 0 (max (common (P.current I ξ) k) (P.waste I k ξ) - I.elim a (fun _ => 0))

theorem stack_fee (S : Low.Stop P.T) (I I' : Mark R) :
    (fun ξ => P.stack I I' (S.time ξ) ξ) = stackFee S P.site P.m J P.Λ I I' (P.T.heat P.Q) := rfl

theorem known_current (I : Mark R) (k : ℕ) : Known k (fun ξ => P.current I ξ k) := by
  intro ξ η h
  dsimp only [current]
  suffices (frozen Report.final (P.coeff I) Report.table (fun j => P.G j ξ) k) =
      frozen Report.final (P.coeff I) Report.table (fun j => P.G j η) k by rw [this]
  ext a b
  simp only [frozen,of_apply,G]
  rw [P.T.known_pair P.Q _ ξ η (h.mono (min_le_left k (min (Report.final a) (Report.final b))))]

theorem known_waste (I : Mark R) (k : ℕ) : Known k (P.waste I k) := by
  intro ξ η h
  exact congrArg (fun M => √(norm 4 M)) (sum_congr rfl fun j hj => by
    rw [P.known_loss j ξ η (h.mono (mem_range.mp hj))])

theorem known_charge (a : ℝ) (I : Mark R) (k : ℕ) : Known k (P.charge a I k) := by
  intro ξ η h
  have hc : common (P.current I ξ) k = common (P.current I η) k :=
    common_congr fun j hj => P.known_current I j ξ η (h.mono hj)
  rw [charge,charge,hc,P.known_waste I k ξ η h]

theorem known_stack (I I' : Mark R) (k : ℕ) : Known k (P.stack I I' k) := by
  intro ξ η h
  have he : (fun j : Fin K => if j.val < k then P.T.heat P.Q j ξ else 0) =
      (fun j : Fin K => if j.val < k then P.T.heat P.Q j η else 0) := by
    funext j
    split
    next hj => exact P.T.known_heat P.Q j ξ η (h.mono hj.le)
    next => rfl
  rw [stack,stack,he]

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
