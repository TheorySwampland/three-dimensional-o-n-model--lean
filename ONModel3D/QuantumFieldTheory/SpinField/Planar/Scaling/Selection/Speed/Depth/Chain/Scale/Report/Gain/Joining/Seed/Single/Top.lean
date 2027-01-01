module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Queries
import Mathlib.Tactic.Linarith

/-! All selected root queries are at the top generation. Their
individual packets fit below the initial horizon and require no
additional ancestry assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Shield.Lattice
open Joining.Experiment (Layout)
open Issue (source)

variable {m n ℓ N R k v last : ℕ} {L : Layout m} {o : Space}
    {σ : Layer.Sensor L} {α δ β : ℝ}
    {I : Finset (Query L n ℓ N v R o)}

theorem batch (g : Scene L ℓ N v R o σ) (c : Choice R (ranks n R) k α δ β)
    (mask : Issue L n → Prop) (hs : (I : Set _).Pairwise (g.mesh mask).apart)
    (hi : ∀ i ∈ I, L.level (source i.val) = N) :
    Frontier.Batch (course (folder c g.positive g.raised mask) 1 last) 0 I := by
  let F := folder c g.positive g.raised mask
  let M := g.mesh mask
  let H := F.stamp 0
  let D := Mesh.capacity R (ranks n R) (2*k)
  refine ⟨Nat.zero_le _,fun _ _ => Nat.zero_le _,hs,?_⟩
  have hu (i) (h : i ∈ I) : (H.packet M.balls i).card ≤ H.fee := by
    apply H.shallow _ _ (M.balls.positive i)
    have hh := M.paid i
    change 5000*R*size m ℓ N (L.level (source i.val)) ≤ M.balls.radius i at hh
    rw [hi i h,size_self,mul_one] at hh
    have he : H.horizon = 2*R := cap_zero ..
    rw [he]
    linarith only [hh,mul_le_mul_of_nonneg_right H.large (M.balls.positive i).le,
      Nat.cast_nonneg (α := ℝ) R]
  change (H.book M.balls I).card ≤ 2 * H.due D * I.card
  rw [Nat.mul_comm _ I.card]
  exact (card_biUnion_le_card_mul I _ _ hu).trans (Nat.mul_le_mul_left _ (by
    unfold Ledger.Stamp.due
    omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
