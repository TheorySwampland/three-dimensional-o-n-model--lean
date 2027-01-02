module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Group
import Mathlib.Tactic.Choose

/-! The list formed by the disjoint union of the selected images passes the same batch test as a single sparse probe list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Shield.Layer (Issue Sensor Spot)
open Shield.Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

open March (Band Zone Visit)
open Mesh (capacity)
open Ledger (Stamp)
open Shield.Tree (expense)
open Raw.Gate (list warning registered)
open Frontier (Layout Batch)
variable {α δ β : ℝ} {m₀ : ℕ}

namespace MeshScale

variable {X Y : Space} {a₀ a₁ D : ℝ} {V U : Finset (Query L n ℓ M w R z)}

variable {I : Type} {S₀ : Finset I} {P : I → Space} {A : I → ℝ}
    {J : I → Finset (Query L n ℓ M w R z)}
open Raw.Gate (Bundle Pick Test cover_card width_sharing merged all_choices)
open Real (exp log)
variable {C e t P₁ : ℝ} {c : Choice R (ranks n R) m₀ α δ β}

theorem Parcel.batch (c : Choice R (ranks n R) m₀ α δ β) (hk : k < M)
    (hp : Gaps P A) (hC : 0 < C) (ht : 0 < t)
    (hh : exp e * (t^(-P₁))^S₀.card < 1)
    (he : u.Allowance (L := L) M R P A C e)
    (h : ∀ i ∈ S₀, u.Parcel G r m₀ (P i) (A i) (C*(P₁*log t)) (J i)) :
    Frontier.Batch (Zoom.ledger G c r k d) 1 (S₀.biUnion J) := by
  refine G.grouped c r k d hk ?_ ?_ (Parcel.pairwise hp h)
    (Parcel.payment c hp hC ht hh he h)
  · intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    exact (h i hi).distance _ hj
  intro j hj
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  exact (h i hi).side _ hj

open MeasureTheory
open Frontier (reading total moment)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Query L n ℓ M w R z → Ω → ℝ} {B : I → Bundle Ω} {q : ℝ}

def Represents (u : MeshScale m) (G : Scene L ℓ M w R z σ) (r : Issue L n → Prop)
    (m₀ : ℕ) (X : Space) (a D : ℝ) (Z : Query L n ℓ M w R z → Ω → ℝ) (B : Bundle Ω) :=
  ∀ S ∈ B.lists, ∃ V : Finset (Query L n ℓ M w R z),
    u.Parcel G r m₀ X a D V ∧ V.card = S.card ∧ ∀ x, reading V Z x = B.read S x

theorem unweighted (c : Choice R (ranks n R) m₀ α δ β) (hk : k < M)
    (hp : Gaps P A) (hC : 0 < C) (ht : 0 < t) (h₀ : 0 ≤ e)
    (he : u.Allowance (L := L) M R P A C e)
    (h : ∀ i, u.Represents G r m₀ (P i) (A i) (C*(P₁*log t)) Z (B i))
    (hq : ∀ i, (B i).q = q) (hm : ∀ i, total (B i).lists (B i).q ≤ t^(-P₁))
    (hZ : ∀ V, Frontier.Batch (Zoom.ledger G c r k d) 1 V → moment μ Z V ≤ q^V.card)
    (S : Finset I) :
    moment μ (fun i => (B i).score) S ≤ exp e * (t^(-P₁))^S.card := by
  refine all_choices h₀ (Real.rpow_nonneg ht.le _) hm ?_ S
  intro S hs f hf
  choose! V hv hc hr using fun i hi => h i (f i) (hf i hi)
  refine merged hq (Parcel.disjoint hp hv) hc hr ?_
  let dec : DecidableEq (Query L n ℓ M w R z) := inferInstance
  have eq : (fun a b : Query L n ℓ M w R z => Classical.propDecidable (a = b)) = dec :=
    Subsingleton.elim _ _
  rw [eq]
  exact hZ _ (Parcel.batch c hk hp hC ht hs he hv)

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
