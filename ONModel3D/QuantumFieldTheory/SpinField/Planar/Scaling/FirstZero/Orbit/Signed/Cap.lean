module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Allowed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Bound.Fresh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw.Draw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Draw

/-! After the origin draw, every tip charge above the degree cap
vanishes uniformly in the admissible exterior words on this tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Budget BudgetAt Band Fits FitsAt)
open Replica.Free (Legs)

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {U : Tail} {k : ℕ}

theorem raw_cap_at (hf : FitsAt Q A S) (h : SampleAt ν X₀ z μ Γ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (d i j l m : ℕ) (hz : k+2 < l ∨ k+2 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Coupled.Clear A a.2 P N → P.length + N.length ≤ d →
      |Coupled.raw ν z S a P N i j l m| ≤ ε := by
  obtain ⟨c, _, hc⟩ := hf.room
  have hle : c ≤ A.ρ / 2 := by linarith only [hc.width, hc.pos]
  have ht := Flow.capped_at hf h hc true (i+j+d) l m (hz.imp (hd.zero l) (hd.zero m)) hε
  have hs := ((Cloud.smooth_spot 0).mono (cluster_le U)).located c hc.pos
  filter_upwards [ht, hs] with a ha hspot P N hclear hlen
  rw [Coupled.raw_right]
  refine Coupled.draw_one_bound (Cloud.cube_prob ..) fun u hu hm => ?_
  exact ha (hclear.prepend hle fun t hmem => (hspot _ (hm t hmem)).le)
    (by rw [List.length_append, hu]; omega)

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {U : Tail} {k : ℕ}

theorem raw_cap (hf : Fits Q A S) (h : Sample ν X₀ z μ Δ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (d i j l m : ℕ) (hz : k+2 < l ∨ k+2 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Coupled.Clear A a.2 P N → P.length + N.length ≤ d →
      |Coupled.raw ν z S a P N i j l m| ≤ ε :=
  raw_cap_at hf.general h.general hd d i j l m hz hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed
