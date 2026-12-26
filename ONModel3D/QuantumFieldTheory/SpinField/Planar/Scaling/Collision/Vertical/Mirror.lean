module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Allowed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mean

/-! A single form at the origin reads the target and all marks of a
finite family at either endpoint. The common mesh is chosen after
the radii, so every dyadic shell is reflected exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter
open Cloud (spot power)
open Lower (spread spread_all spread_snd window zone)
open Replica.Free (mirrorDose)

private theorem mirror_all (Δ : ℝ) :
    ∀ᶠ p in spread, ∀ r ∈ p.1, mirrorDose 0 (middle p.2.2) (window (zone Δ r) p.2.2) =
      window (ringAt true Δ r) p.2.2 := by
  refine spread_all (P := fun r a => mirrorDose 0 (middle a.2) (window (zone Δ r) a.2) =
    window (ringAt true Δ r) a.2) (eventually_curry_iff.mpr ?_)
  filter_upwards [Lower.radial_dyadic] with r hr
  exact (Cloud.mesh_limit.mono_left Cloud.cluster_le).eventually (mirror_window Δ hr)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem mirror_read (h : Regular ν z Δ) {c : ℝ} (hc : Dyadic c)
    (K : ℝ) (b : Bool) (i j : ℕ) (m n : ℝ) :
    ∀ᶠ p in spread, ∀ f : Form, Allowed ν z b c K p.2 f →
      ∃ g : Form, Bounded ν z c K p.2 g ∧
        f (target (spot (center b) p.2) i j m n) = g (target (spot 0 p.2) i j m n) ∧
        ∀ r ∈ p.1, f (marked b Δ r p.2 i j) = g (marked false Δ r p.2 i j) := by
  cases b
  · exact Eventually.of_forall fun _ f hf => ⟨f, hf, rfl, fun _ _ => rfl⟩
  filter_upwards [spread_snd.eventually (allowed_flip h hc K), mirror_all Δ] with p ha hw f hf
  refine ⟨pull p.2.2 f, ha f hf, ?_, ?_⟩
  · simp only [target, map_add, map_smul, pull_power, mirror_spot, center, ↓reduceIte]
  · intro r hr
    change f (Cloud.raise (window (ringAt true Δ r) p.2.2) (power (spot Pole.tip p.2) i j)) =
      pull p.2.2 f (Cloud.raise (window (zone Δ r) p.2.2) (power (spot 0 p.2) i j))
    rw [pull_raise, mirror_spot, hw r hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
