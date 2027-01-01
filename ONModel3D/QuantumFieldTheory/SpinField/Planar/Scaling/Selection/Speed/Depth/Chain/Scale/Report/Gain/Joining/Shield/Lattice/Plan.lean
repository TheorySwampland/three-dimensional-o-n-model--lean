module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.LocalOpening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Repeat
import Mathlib.Tactic.Linarith

/-! The localized ledger on the true physical chart has the same
width, cutoff and total count as its geometric parent. Its batches
carry the additional common-scale information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)
variable {mask : Issue L n → Prop}
    {u w : Query L n ℓ N v R o}

variable {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L n ℓ N v R o)}

namespace Scene

variable (g : Scene L ℓ N v R o σ)

variable {g} {c : Choice R (ranks n R) m₀ α δ β}

abbrev planAt (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop) (k d : ℕ) :=
  plan (folder c g.positive g.raised mask) (N-k) (N+1-d) v

theorem plan_order (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop) (k d : ℕ) :
    g.Order mask (g.planAt c mask k d) := ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

theorem plan_width (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop) (k d : ℕ) :
    (g.planAt c mask k d).width = dueAt n R m₀ := rfl

theorem plan_short (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop) (k d : ℕ)
    (I : Finset (Query L n ℓ N v R o)) :
    (I.filter fun i => (g.planAt c mask k d).level i < (g.planAt c mask k d).pivot).card ≤
      countAt m n R v (N-k) := (g.plan_order c mask k d).count le_rfl I

theorem positive_level (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop)
    (u : Query L n ℓ N v R o) : 0 < (folder c g.positive g.raised mask).level u := by
  change 0 < N+1-L.level (source u.val)
  exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le u.property.1)

theorem plan_height (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop)
    (u : Query L n ℓ N v R o) :
    2*(g.mesh mask).width u ≤
      (folder c g.positive g.raised mask).height ((folder c g.positive g.raised mask).level u) :=
  (cap_home (R := R) (ℓ := ℓ) u.property.1).ge

theorem plan_zero (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop)
    (hv : 512*span R (ranks n R) m₀ ≤ v) :
    (folder c g.positive g.raised mask).height 0 ≤ 2*v := by
  change capAt m ℓ N R 0 ≤ 2*v
  rw [cap_zero]
  linarith only [c.wide,hv,c.big]

theorem plan_stop (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (mask : Issue L n → Prop)
    (u : Query L n ℓ N v R o)
    (he : (folder c g.positive g.raised mask).level u ≤ N+1-d) :
    d ≤ L.level (source u.val) := by
  have := g.positive_level c mask u
  change N+1-L.level (source u.val) ≤ N+1-d at he
  change 0 < N+1-L.level (source u.val) at this
  omega

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
