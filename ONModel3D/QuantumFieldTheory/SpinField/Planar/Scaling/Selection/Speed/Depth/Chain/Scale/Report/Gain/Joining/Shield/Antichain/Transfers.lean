module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Layer

/-! Each marked history carries its own real reading and the continuation obtained by always choosing the empty branch. Finishing early leaves both readings unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop


open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}

structure Transfers (m : ℕ) (H : ℝ) (E : ℕ → Objects) (cost : ℕ → Finset Site → ℝ)
    (N : ℕ) (B : ℝ) (P : ℕ → Register Site → ℝ → ℝ → Prop) : Prop where
  finish : ∀ R x z, P N R x z → |x| ≤ B ∧ z = x
  split : ∀ j < N, ∀ R x z, P j R x z → (|x| ≤ B ∧ z = x) ∨
    ∃ (D : Objects) (f q : Marked → ℝ), z = q Draw.empty ∧
      x = ∑ p ∈ Draw.attached m H (E j) (R.current j), Draw.price p.1 *
        ((∏ X ∈ p.1, cost j X) * if p.1 ∈ packets H D then f p else 0) ∧
      ∀ p ∈ Draw.attached m H (E j) (R.current j), p.1 ∈ packets H D →
        P (j+1) (Draw.advanceRegister R j m p) (f p) (q p)

theorem halt (hH : 0 ≤ H) (hw : capacity H ≤ w) (hv : ∀ j, 0 ≤ v j)
    (hj : j ≤ N) (hx : |x| ≤ B) : Layer B w N v j R x x := by
  have hc : (Translation.Packet.grid ∅ hH).Capacity w :=
    le_trans (Translation.Packet.grid_capacity ..) (Nat.cast_le.mpr hw)
  induction hj using Nat.decreasingInduction generalizing R with
  | self => exact .done hx
  | of_succ j h ih =>
    refine Precision.Partition.step (S := (∅ : Finset Unit)) (U := fun _ => ∅) (Y := fun _ => ∅)
      (w := fun _ => 0) (m := fun _ => 0) (f := fun _ => x) (g := fun _ => x)
      h hc (fun _ => le_rfl) (by simp) (by simp) (fun _ => by simpa using hv j) ?_ ?_
    · simp [Precision.Partition.total]
    intro V _ _
    simp only [Precision.Partition.rest,Precision.Partition.free,filter_empty]
    simp only [Precision.Partition.total,powerset_empty,sum_singleton,prod_empty,one_mul]
    exact ih

theorem Transfers.layers (h : Transfers m H E cost N B P)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B) (hv : ∀ i, 0 ≤ v i)
    (hp : ∀ j < N, ∀ X, 0 ≤ cost j X)
    (hc : ∀ j < N, Draw.Priced m (E j) (cost j) (v j))
    (hj : j ≤ N) (ha : P j R x z) : Layer B w N v j R x z := by
  induction hj using Nat.decreasingInduction generalizing R x z with
  | self =>
    obtain ⟨hh,rfl⟩ := h.finish _ _ _ ha
    exact .done hh
  | of_succ j hj ih =>
    rcases h.split _ hj _ _ _ ha with ⟨hh,rfl⟩|⟨D,f,q,rfl,hx,hy⟩
    · exact halt hH hw hv hj.le hh
    exact Draw.step hH hj hw hB hv (hp _ hj) (hc _ hj) hx (fun p h₁ h₂ => ih (hy _ h₁ h₂))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
