module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Screen
import Mathlib.Tactic.Linarith

/-! The physical guard survives every possible final cut. Earlier records therefore extend the long experiment without changing the short one. -/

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

open Shield.Layer (Below)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {h e l : ℕ} {a₀ b₀ : Site} {T : Finset Site}

open Shield.Layer (Scope)
open Shield.Layer.Sensor (board pins children)
open Shield.Raw (Evidence)
open Shield.Raw.Gate (Recorded ringLetters letters_eq)

variable {B U : Type} {b₁ : U → B} {S : Set Space}

open Shield.Layer (Target)
open History (Stage Disclosure)
open Recovery.Letter (Word)

variable {a : List (Stage (Word B m × U))} {m₀ : ℕ} {Q : Ports (L.State B U)}

open Shield.Layer.Spot (Earlier)

namespace MeshScale

theorem Clear.earlier (hh : u.Clear (h+1) v R (axis 1 a₀) S)
    (g₀ : Scene L ℓ (h+1) v R (axis 1 a₀) σ)
    (τ : Target L b₁ a h (Trace.window v a₀) Q)
    (ht : τ.Outer) (hc : Disclosure (b₁ ∘ Prod.snd) a) (he : e ≤ v)
    {D : Frontier.Layout (Query L a.length ℓ (h+1) v R (axis 1 a₀))}
    (ho : g₀.Order (Scene.marked τ.mask) D)
    (hs : 0 ≤ span R (ranks a.length R) m₀) :
    Earlier (g₀.start d m₀ τ ht hc he ho) (u.reserve ℓ σ b₁ S) := by
  refine ⟨fun s _ _ _ => hh.query g₀ s,?_⟩
  intro k _ _ _
  let M := g₀.startPos d m₀ τ
  have hv : (g₀.rim m₀ τ).outer ≤ reach v R := by
    change (v:ℝ) - 2 * span R (ranks a.length R) m₀ ≤ (v:ℝ) + 20*R
    linarith only [hs,Nat.cast_nonneg (α := ℝ) R]
  change (u.reserve ℓ σ b₁ S).Outside (M.raw k) (M.atoms k)
  refine outside ?_ ?_
  · intro p hp
    apply hh.spin (ℓ := ℓ)
    exact ((M.spin_mem (mem_filter.mp hp).1 |>.mp hp).1.le.trans hv)
  intro x hx
  have hc' := (M.cell_mem.mp hx).1
  unfold M at hc' hx
  rw [Scene.start_cell (Scene.start_off hx)] at hc'
  exact hh.cell (hc'.le.trans hv)

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
