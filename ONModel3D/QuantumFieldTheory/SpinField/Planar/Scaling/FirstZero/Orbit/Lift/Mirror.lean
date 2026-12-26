module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Linear.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Allowed.Inner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Window

/-! Once the finite set of dyadic return radii is fixed, the chosen
tail eventually aligns the mesh with every shell and the barrier.
One reflected form then reads both the target and all shell marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Return (Tail)
open Cloud (Stage spot power)
open Lower (window zoneAt)
open Replica.Free (mirrorDose)
open Vertical

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem allowed_flip_at (U : Tail) (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (z : UnitFn)
    {c : ℝ} (hc : Dyadic c) (K : ℝ) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ f : Form,
      Allowed ν z true c K a f → Bounded ν z c K a (pull a.2 f) := by
  filter_upwards [(Cloud.mesh_limit.mono_left (cluster_le U)).eventually (height_flip hc)]
    with a ha f hf V hV
  have hv := hf (reflect a.2 V)
  rw [ha, inner_reflect hν] at hv
  rw [pull_apply]
  exact hv (held_reflect a.2 hV)

private theorem mirror_all_at (q : Cycle) (Γ : Ring.Gauge) :
    ∀ᶠ p in q.spread, ∀ r ∈ p.1, mirrorDose 0 (middle p.2.2) (window (zoneAt Γ r) p.2.2) =
      window (shellAt true Γ r) p.2.2 := by
  refine q.spread_all (P := fun r a => mirrorDose 0 (middle a.2) (window (zoneAt Γ r) a.2) =
    window (shellAt true Γ r) a.2) (eventually_curry_iff.mpr ?_)
  filter_upwards [q.radial_dyadic] with r hr
  exact (Cloud.mesh_limit.mono_left (cluster_le q.main)).eventually (mirror_window_at Γ hr)

theorem mirror_read_at (q : Cycle) (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (z : UnitFn) (Γ : Ring.Gauge) {c : ℝ} (hc : Dyadic c) (K : ℝ) (b : Bool) (i j : ℕ) (m n : ℝ) :
    ∀ᶠ p in q.spread, ∀ f : Form, Allowed ν z b c K p.2 f →
      ∃ g : Form, Bounded ν z c K p.2 g ∧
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

theorem allowed_flip (U : Tail) (h : Regular ν z Δ) {c : ℝ} (hc : Dyadic c) (K : ℝ) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ f : Form,
      Allowed ν z true c K a f → Bounded ν z c K a (pull a.2 f) :=
  allowed_flip_at U h.free z hc K

theorem mirror_read (q : Cycle) (h : Regular ν z Δ) {c : ℝ} (hc : Dyadic c)
    (K : ℝ) (b : Bool) (i j : ℕ) (m n : ℝ) :
    ∀ᶠ p in q.spread, ∀ f : Form, Allowed ν z b c K p.2 f →
      ∃ g : Form, Bounded ν z c K p.2 g ∧
        f (target (spot (center b) p.2) i j m n) = g (target (spot 0 p.2) i j m n) ∧
        ∀ r ∈ p.1, f (marked b Δ r p.2 i j) = g (marked false Δ r p.2 i j) :=
  mirror_read_at q h.free z (Ring.homogeneous Δ) hc K b i j m n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
