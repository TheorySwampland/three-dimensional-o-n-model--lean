module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Allowed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Bound.Fresh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw.Draw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Draw

/-! Read the tip after drawing the two allocations at the origin.
An over-cap charge at the tip vanishes uniformly for all these draws
and for the bounded exterior words in the band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Filter
open Cloud (Stage cluster cluster_le)
open Collision.Ring (Stack)
open Collision.Evolution (Budget Band Fits)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {b : ℕ → ℝ} {k : ℕ}

theorem raw_cap (hf : Fits Q A S) (h : Input ν X₀ z μ Δ) (hb : CollisionLaw μ Δ b)
    (hd : Terminal.Degree b (k+2)) (d i j l m : ℕ) (hz : k+2 < l ∨ k+2 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
      Coupled.Clear A a.2 P N → P.length + N.length ≤ d →
      |Coupled.raw ν z S a P N i j l m| ≤ ε := by
  obtain ⟨c, _, hc⟩ := hf.room
  have hle : c ≤ A.ρ / 2 := by linarith only [hc.width, hc.pos]
  have ht := hf.capped h hb hc true (i+j+d) l m (hz.imp (hd.zero l) (hd.zero m)) hε
  have hs := ((Cloud.smooth_spot 0).mono cluster_le).located c hc.pos
  filter_upwards [ht, hs] with a ha hspot P N hclear hlen
  rw [Coupled.raw_right]
  refine Coupled.draw_one_bound (Cloud.cube_prob ..) fun u hu hm => ?_
  exact ha (hclear.prepend hle fun t hmem => (hspot _ (hm t hmem)).le)
    (by rw [List.length_append, hu]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
