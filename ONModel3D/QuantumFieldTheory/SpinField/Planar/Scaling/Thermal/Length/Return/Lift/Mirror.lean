module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Linear.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Allowed.Inner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Linear

/-! A single vertical reflection aligns both ends of every marked
word. The Gram identity uses only the current active state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift

open Collision Filter
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage Cycle cluster_le)
open Cloud (Stage spot power Vector Term inner)
open Lower (window zoneAt)
open Replica.Free (mirrorLegs mirrorLegs_append mirrorDose mirrorDose_zero)
open Vertical
open Collision.Ring (gram)
open FirstZero.Orbit.Lift (mirror_all_at)

variable {ν : State}

private theorem gram_reflect (hν : Active ν) (z : UnitFn) (n : ℕ)
    (k : ℤ) (u v : Term) :
    gram ν z n 0 (2 * middle n - k) (imageTerm n u).1 (imageTerm n u).2
        (imageTerm n v).1 (imageTerm n v).2 =
      gram ν z n 0 k u.1 u.2 v.1 v.2 := by
  have hp := hν.physical_mirror 0 (middle n) 0
    (mirrorLegs 0 k u.2 ++ v.1) (mirrorLegs 0 k u.1 ++ v.2)
  rw [mirrorDose_zero, mirrorLegs_append, mirrorLegs_append] at hp
  simp only [gram, imageTerm, Vertical.length_legs, Vertical.conjugate_legs, hp]

theorem inner_reflect (hν : Active ν) (z : UnitFn) (n : ℕ) (k : ℤ)
    (U V : Vector) :
    inner ν z n 0 (2 * middle n - k) (reflect n U) (reflect n V) =
      inner ν z n 0 k U V := by
  simp only [Cloud.inner, reflect, Cloud.sum_act, Cloud.sum_pure, gram_reflect hν]

section

variable {ρ : Path}

theorem allowed_flip_at (U : Tail) (hν : ∀ n, Active (ρ n)) (z : UnitFn)
    {c : ℝ} (hc : Dyadic c) (K : ℝ) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ f : Form,
      Allowed (ρ a.2) z true c K a f → Bounded (ρ a.2) z c K a (pull a.2 f) := by
  filter_upwards [(Cloud.mesh_limit.mono_left (cluster_le U)).eventually (height_flip hc)]
    with a ha f hf V hV
  have hv := hf (reflect a.2 V)
  rw [ha, inner_reflect (hν a.2)] at hv
  rw [pull_apply]
  exact hv (held_reflect a.2 hV)

theorem mirror_read_at (q : Cycle) (hν : ∀ n, Active (ρ n))
    (z : UnitFn) (Γ : Ring.Gauge) {c : ℝ} (hc : Dyadic c) (K : ℝ) (b : Bool) (i j : ℕ) (m n : ℝ) :
    ∀ᶠ p in q.spread, ∀ f : Form, Allowed (ρ p.2.2) z b c K p.2 f →
      ∃ g : Form, Bounded (ρ p.2.2) z c K p.2 g ∧
        f (target (spot (center b) p.2) i j m n) = g (target (spot 0 p.2) i j m n) ∧
        ∀ r ∈ p.1, f (markedAt b Γ r p.2 i j) = g (markedAt false Γ r p.2 i j) := by
  cases b
  · exact Eventually.of_forall fun _ f hf => ⟨f, hf, rfl, fun _ _ => rfl⟩
  filter_upwards [q.spread_snd.eventually (allowed_flip_at q.main hν z hc K), mirror_all_at q Γ]
    with p ha hw f hf
  refine ⟨pull p.2.2 f, ha f hf, ?_, ?_⟩
  · simp only [target, map_add, map_smul, pull_power, mirror_spot, center, ↓reduceIte]
  · intro r hr
    change f (Cloud.raise (window (shellAt true Γ r) p.2.2) (power (spot Pole.tip p.2) i j)) =
      pull p.2.2 f (Cloud.raise (window (zoneAt Γ r) p.2.2) (power (spot 0 p.2) i j))
    rw [pull_raise, mirror_spot, hw r hr]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift
