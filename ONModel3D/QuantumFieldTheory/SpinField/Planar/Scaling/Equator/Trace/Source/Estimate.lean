module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Experiment

/-! Passing from a finite vector balance to an experiment on real spins.
Only the constant and first time moment of its scalar primitive have
to be represented by positive-distance mirror readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace

open Critical Filter
open Collision (State)
open scoped Topology

theorem Mirror.Reads.change {ν : State} {X : ℕ → Mirror ν} {r u : ℕ → ℕ → ℝ}
    (h : Mirror.Reads X r)
    (he : Tendsto (fun z : ℕ × ℕ => |u z.1 z.2 - r z.1 z.2|) (atTop.curry atTop) (𝓝 0)) :
    Mirror.Reads X u := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),
    eventually_curry_iff.mp (he.eventually_le_const (half_pos hε))] with s hs hsmall
  obtain ⟨d, B, hb, hlate⟩ := hs
  refine ⟨d, B, hb, ?_⟩
  filter_upwards [hlate, hsmall] with j hj hnear
  obtain ⟨m, k, Y, h₀, h₁, h₂, h₃⟩ := hj
  exact ⟨m, k, Y, h₀, h₁, h₂,
    (abs_sub_le _ _ _).trans ((add_le_add hnear h₃).trans_eq (add_halves ε))⟩

namespace Experiment

open Difference Source

variable {ν : State} (e : Experiment ν) (S : LatticeFamily) (p : RealTest)
    (w : Word) (i : Fin 3) (R : ℕ → ℕ → ℕ)

def vector (s j : ℕ) :=
  balance ν S (probeUnit ν S p) (mesh j) w (e.sensor s j) (e.contact s j)

def price (s j : ℕ) :=
  budget (e.sensor s j).sites (e.vector S p w s j) i (R s j) (mesh j) w.move

def traceMoment (s j : ℕ) :=
  moment (e.sensor s j).sites (e.vector S p w s j) i (R s j) (mesh j) w.move

structure Estimate : Prop where
  inside : ∀ᶠ s in atTop, ∀ᶠ j in atTop, Encloses (mesh j) w (e.sensor s j)
  small : Tendsto (Function.uncurry (e.price S p w i R)) (atTop.curry atTop) (𝓝 0)
  mirror : Mirror.Reads e.mirror (e.traceMoment S p w i R)

variable {e S p w i R}

theorem Estimate.checks (h : e.Estimate S p w i R) (hS : IsRawField S) :
    e.Checks S p w := by
  have hi : ∀ᶠ z : ℕ × ℕ in atTop.curry atTop,
      Encloses (mesh z.2) w (e.sensor z.1 z.2) := eventually_curry_iff.mpr h.inside
  constructor
  · refine squeeze_zero_norm' ?_ h.small
    filter_upwards [hi] with z hx
    rw [Real.norm_eq_abs]
    let T := e.sensor z.1 z.2
    have he := drift_bound ν (probeUnit ν S p) (mesh z.2) w T (e.contact z.1 z.2)
      i (R z.1 z.2) hS hx
    rw [Sensor.drift_eq] at he
    exact he
  · apply h.mirror.change
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h.small
    filter_upwards [hi] with z hx
    exact trace_bound ν (probeUnit ν S p) (mesh z.2) w (e.sensor z.1 z.2) (e.contact z.1 z.2)
      i (R z.1 z.2) hS hx

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace
end
