module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room

/-! A transfer has a single distribution on stacks for all sufficiently
fine exterior tests. Its support spends a prescribed amount, independently
of which radii are selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution

open Filter
open Cloud (Stage cluster)
open Collision.Ring (Stack)
open Replica.Free (Legs)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

structure Result (Q : Budget ν z Δ) (A : Band) (S : Stack) (D : Ensemble)
    (e : Bool) (k d : ℕ) (v w : ℝ × ℝ) (E L : ℝ) : Prop where
  prob : Average D
  fit : ∀ R ∈ D.support, Fits Q A R
  spent : ∀ R ∈ D.support, R.total Q.M = L + S.total Q.M
  bound : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
    Fresh A e c a.2 P N → P.length+N.length ≤ d →
      |value D ν z e k v a P N - channel ν z S e k w a P N| ≤ E

theorem mean_bound {B : Finset ℝ} {f g : ℝ → ℝ} {E : ℝ} (hp : 0 < B.card)
    (h : ∀ r ∈ B, |f r - g r| ≤ E) : |Lower.mean B f - Lower.mean B g| ≤ E := by
  have he := Lower.mean_close (f := fun r => f r - g r) (c := 0) (ε := E) hp
    (fun r hr => by rw [sub_zero]; exact h r hr)
  simpa only [sub_zero,Lower.mean,Finset.sum_sub_distrib,sub_div] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution
end
