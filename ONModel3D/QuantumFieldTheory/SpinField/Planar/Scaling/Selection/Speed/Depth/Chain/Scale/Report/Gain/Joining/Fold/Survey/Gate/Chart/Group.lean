module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Ledger
import Mathlib.Tactic.Linarith

/-! Start the common inspection at level one. The entire normalized cluster already fits at this level, so the zero-level path test is unnecessary. -/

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

variable {σ : Sensor L}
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

namespace Scene

theorem grouped (G : Scene L ℓ M w R z σ)
    (c : Choice R (ranks n R) m₀ α δ β) (r : Issue L n → Prop)
    (k d : ℕ) (hk : k < M) {I : Finset (Query L n ℓ M w R z)}
    (hc : ∀ i ∈ I, dist z ((G.mesh r).center i) ≤ 2)
    (hs : ∀ i ∈ I, (G.mesh r).side i ≤ 1/4)
    (ha : (I : Set (Query L n ℓ M w R z)).Pairwise (G.mesh r).apart)
    (hn : (G.bookAt r m₀ (2*R) I).card ≤ 2*dueAt n R m₀ * I.card) :
    Batch (Zoom.ledger G c r k d) 1 I := by
  let F := folder c G.positive G.raised r
  have hb : Batch (course F (M-k) (M+1-d)) 1 I :=
    ⟨Nat.sub_pos_of_lt hk,fun i _ => G.positive_level c r i,ha,
      (G.book_count c r k d I).trans_le hn⟩
  refine Zoom.batch (LocalList.batch ?_ hb) (fun h => (Nat.one_ne_zero h).elim)
  refine ⟨?_,fun h => (Nat.one_ne_zero h).elim⟩
  intro i hi j hj
  rw [ite_eq_right Nat.one_ne_zero]
  have hR : 100 ≤ (R:ℝ) := by exact_mod_cast G.big
  have hw (i) (hi : i ∈ I) : (G.mesh r).width i ≤ R*(1/4:ℝ) :=
    mul_le_mul_of_nonneg_left (hs i hi) (Nat.cast_nonneg _)
  have ht : F.height 1 = 2*R := by
    change capAt m ℓ M R 1 = _
    rw [capAt,Nat.add_sub_cancel,min_self,size_self,mul_one]
  rw [ht]
  change dist ((G.mesh r).center i) ((G.mesh r).center j) +
    (G.mesh r).width i + (G.mesh r).width j ≤ 2*R
  have h₁ := hc i hi
  rw [dist_comm] at h₁
  linarith only [hR,hw i hi,hw j hj,h₁,hc j hj,
    dist_triangle ((G.mesh r).center i) z ((G.mesh r).center j)]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
