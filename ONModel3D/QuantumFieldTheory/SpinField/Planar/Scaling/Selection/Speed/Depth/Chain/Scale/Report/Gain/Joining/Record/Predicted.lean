module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow

/-! At fixed radius the complete posterior passes to the original
stationary source, including its common order and normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Taylor (table)
open Carrier.Contact (Words Follows)
open Carrier.Tier (Route)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] {m : ℕ} {ι : Type*} {L : Filter ι}

def origin (n : ℕ) : ↥(box n) := ⟨0,by simp [box,Fintype.mem_piFinset]⟩

def predicted (b : U → A) (l : List (Stage (Word A m × U))) (μ : Schedule)
    {p q : Letters A} (hp : ∀ S y, 0 < entries p S y) (hq : ∀ S y, 0 < entries q S y)
    (K : Word A m → Law U) (n : ℕ) : Word A n → ℝ :=
  correction b l μ (blockTable p hp m n) K (table q hq (box n)) (origin n)

variable [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {b : U → A} {l : List (Stage (Word A m × U))} {J : Word A m → Law U}
    {r : Route A (Word A m)} {G : Book (Word A m) U}
    {p p' : ι → Letters A} {q : Letters A} {K : ι → Word A m → Law U}

theorem predicted_limit (t : Track A r J b G) (h : Matches l J G)
    (μ : Schedule) (hp : Words L p q) (hp' : Words L p' q)
    (h₀ : ∀ i S y, 0 < entries (p i) S y) (h₀' : ∀ i S y, 0 < entries (p' i) S y)
    (h₁ : ∀ S y, 0 < entries q S y)
    (hk : ∀ x u, Tendsto (fun i => (K i x).mass u) L (𝓝 ((J x).mass u)))
    (n : ℕ) (y : Word A n) :
    Tendsto (fun i => predicted b l μ (h₀ i) (h₀' i) (K i) n y)
      L (𝓝 (source μ r q q h₁ h₁ n y)) := by
  have hs := h.source t μ (blockTable q h₁ m n) (table q h₁ (box n)) (origin n) y
  change Tendsto _ _ (𝓝 (routeSource μ (origin n).val (table q h₁ (box n)) r (blockTable q h₁ m n) y))
  rw [← hs]
  exact correction_limit (P := fun i => blockTable (p i) (h₀ i) m n)
    (Q := blockTable q h₁ m n) (T := fun i => table (p' i) (h₀' i) (box n))
    (T₀ := table q h₁ (box n)) (fun x => hp _ ((group A n m).symm x)) hk
    (fun z => hp' (box n) z) b l μ (origin n) y

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
