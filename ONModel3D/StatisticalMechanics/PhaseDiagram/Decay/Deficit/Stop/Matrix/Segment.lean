module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Project
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Result

/-! Assembling the hypotheses for a group in the row estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

open Schatten (JumpTerrace)
open Ladder.Walk (Entry)

variable {I I' : Mark R} {β ζ C₀ : ℝ} {i₀ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A fixed set of rows on a subinterval of a test. -/
structure Segment (P : Board μ s w R K J) (act : ℕ → Record K → Prop)
    (I : Mark R) (β : ℝ) (Y : Type) [Fintype Y] [DecidableEq Y] where
  start : ℕ
  stop : ℕ
  row : Cell J K ↥(slab s w R) → ℝ
  proj : Project row (P.coeff I)
  lay : Matrix Y (Cell J K ↥(slab s w R)) ℝ
  group : (Entry ↥(slab s w R) → Entry ↥(slab s w R) → ℝ) → Matrix Y Y ℝ
  lay_le : Schatten.top lay ≤ 1
  group_pos : ∀ D, Kernel D → (group D).PosSemidef
  alive : ∀ a, row a ≠ 0 → stop < Report.final a
  frozen_eq : ∀ k ≤ stop, ∀ ξ, frozen Report.final row Report.table (fun j => P.G j ξ) k =
    layᵀ * group (P.G k ξ) * lay
  lift_eq : ∀ k ≤ stop, ∀ ξ, lift Report.final row Report.table k (P.loss k ξ) =
    layᵀ * group (P.loss k ξ) * lay
  stop_le : stop < K
  shelter : ∀ k ξ, live act k ξ →
    (∃ U : Matrix Y Y ℝ, U.PosSemidef ∧ norm (7/2) U ≤ β ∧
      ∀ l ≤ k, start ≤ l → l ≤ stop → Below (group (P.G l ξ)) U) ∧
    ∀ F : Finset ℕ, (∀ l ∈ F, l < k ∧ start ≤ l ∧ l ≤ stop) →
      norm (7/2) (∑ l ∈ F, group (P.loss l ξ)) ≤ β

namespace Segment

variable (U : Segment P act I β Y)

/-- The one-step bound after restriction to the selected rows. -/
def Steps (I' : Mark R) (f : Record K → ℝ) : Prop :=
  ∀ j < K, ∀ ξ, live act j ξ → U.start ≤ j → j ≤ U.stop →
    Row.Jump (raise Report.final U.row (P.coeff I') Report.table j (P.H j ξ)) (f ξ^2)

/-- Transfer the estimates of the rectangle to the selected rows. -/
def terrace (U : Segment P act I β Y) (hs : AtStop (P := P) S act)
    (I' : Mark R) (i₀ : ℕ)
    (M : Record K → Matrix (Cell J K ↥(slab s w R)) (Cell J K ↥(slab s w R)) ℝ)
    (r d j : Record K → ℝ) (hM : ∀ ξ, (M ξ).PosSemidef)
    (hm : ∀ k ≤ K, ∀ ξ, Below (cut Report.final k
      (frozen Report.final (P.coeff I') Report.table (fun k => halted act P.G k ξ) k)) (M ξ))
    (hr : ∀ ξ, Rough K (P.rectangle act I I' ξ) (r ξ))
    (hd : Cut.Divided S.chance.tree K ζ C₀ act (driftBlock P.site P.m J P.Λ I I' (P.F S)) d)
    (hj : U.Steps I' j) :
    JumpTerrace S.chance.tree K (Cell J K ↥(slab s w R)) (Entry ↥(slab s w R)) Y ζ C₀ β i₀ where
  e := Report.final
  row := U.row
  col := P.coeff I'
  p := Report.table
  ε := S.chance.noise
  G := P.G
  H := P.H
  F := P.F S
  Λ := P.loss
  act := act
  start := U.start
  stop := U.stop
  lay := U.lay
  group := U.group
  column := M
  rough := r
  drift := d
  jump := fun ξ => j ξ^2
  is_noise := S.chance.is_noise
  kernel := P.kernel
  loss := P.loss_kernel
  G_known := fun k _ => P.T.known_pair P.Q k
  H_known := P.known_H
  Λ_known := fun k _ => P.known_loss k
  act_known := hs.known_act
  step := P.step S
  lay_le := U.lay_le
  group_pos := U.group_pos
  alive := U.alive
  frozen_eq := U.frozen_eq
  lift_eq := U.lift_eq
  stop_le := U.stop_le
  shelter := U.shelter
  column_pos := hM
  column_le := hm
  rough_le := fun ξ => U.proj.rough (hr ξ)
  jump_nonneg := fun ξ => sq_nonneg (j ξ)
  jump_le := hj
  segments := fun t ht i _ => U.proj.divided hd t ht i

/-- The noise in a group within the live interval. -/
def noise (I' : Mark R) (ξ : Record K) :=
  Schatten.rows (fun u => live act u.1.val ξ ∧ U.start ≤ u.1.val ∧ u.1.val ≤ U.stop)
    (Schatten.stack K fun k => raise Report.final U.row (P.coeff I') Report.table k
      (held (live act) P.H k ξ))

end Segment
end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
