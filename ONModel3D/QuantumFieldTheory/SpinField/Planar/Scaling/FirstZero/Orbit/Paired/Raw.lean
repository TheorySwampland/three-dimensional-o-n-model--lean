module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw

/-! The two endpoint windows shrink along the same tail. The finite-mesh
exterior estimate applies to all allocations of a bounded degree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Coupled (Clear raw)
open Collision.Ring (Stack)
open Collision.Evolution (Fits FitsAt Budget BudgetAt Band)
open Replica.Free (Legs)

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack}

theorem raw_bound_at (U : Tail) (hn : (U.val : Filter ℕ) ≤ Γ.net)
    (hs : FitsAt Q A S) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → ∀ i j l m, i+j+l+m+P.length+N.length ≤ d →
      |raw ν z S a P N i j l m| ≤ M :=
  Coupled.raw_bound_at hs d (cluster_le U)
    (((tendsto_snd.mono_left curry_le_prod).mono_left (stage_le U)).mono_right hn)

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem raw_bound (U : Tail) (hs : Fits Q A S) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → ∀ i j l m, i+j+l+m+P.length+N.length ≤ d →
      |raw ν z S a P N i j l m| ≤ M :=
  raw_bound_at U (Γ := Ring.homogeneous Δ) U.property hs.general d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
