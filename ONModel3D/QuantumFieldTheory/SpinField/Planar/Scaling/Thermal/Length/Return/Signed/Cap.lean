module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.Allowed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Bound.Fresh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw.Draw
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Draw

/-! After the origin draw, every tip charge above the degree cap
vanishes uniformly in the admissible exterior words on this tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

open Collision Filter
open FirstZero.Orbit (stage cluster_le unitReading)
open FirstZero.Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Replica.Free (Legs)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Evolution.Band} {S : Stack}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {U : Tail} {k : ℕ}

theorem raw_cap_at (hf : FitsAt Q A S) (h : SampleAt ν X₀ z μ Γ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (d i j l m : ℕ) (hz : k+2 < l ∨ k+2 < m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Coupled.Clear A a.2 P N → P.length + N.length ≤ d →
      |Coupled.raw (ν a.2) z S a P N i j l m| ≤ ε := by
  obtain ⟨c, _, hc⟩ := hf.room
  have hle : c ≤ A.ρ / 2 := by linarith only [hc.width, hc.pos]
  have ht := Flow.capped_at hf h hc true (i+j+d) l m (hz.imp (hd.zero l) (hd.zero m)) hε
  have hs := ((Cloud.smooth_spot 0).mono (cluster_le U)).located c hc.pos
  filter_upwards [ht, hs] with a ha hspot P N hclear hlen
  rw [Coupled.raw_right]
  refine Coupled.draw_one_bound (Cloud.cube_prob ..) fun u hu hm => ?_
  exact ha (hclear.prepend hle fun t hmem => (hspot _ (hm t hmem)).le)
    (by rw [List.length_append, hu]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed
