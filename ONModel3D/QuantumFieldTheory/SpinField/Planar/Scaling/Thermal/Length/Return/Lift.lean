module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift.Mirror

/-! Transfer a single shell mark at either endpoint on the same
finite set of return radii and the same mesh state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift

open Collision Filter
open FirstZero.Orbit (Cycle stage stage_le cluster_le reading unitReading)
open Cloud (spot)
open Collision.Lower (mean)
open Layers (LowersAt)
open Vertical (Form Allowed Dyadic marked markedAt target center)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {c ε m n : ℝ} {q : Cycle} {i j : ℕ}

theorem move_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c) (hd : Dyadic c)
    (e : Bool) (hi : LowersAt q ν z Γ c i m) (hj : LowersAt q ν z Γ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Allowed (ν p.2.2) z e c K p.2 f →
      |mean p.1 (fun r => f (markedAt e Γ r p.2 i j)) -
        f (target (spot (center e) p.2) i j m n)| ≤ ε := by
  filter_upwards [mirror_read_at q h.free z Γ hd K e i j m n,mark_transfer_at h hc hi hj K hε]
    with p he ht f hf
  obtain ⟨g,hg',hx,hr⟩ := he f hf
  have hsum : mean p.1 (fun r => f (markedAt e Γ r p.2 i j)) =
      mean p.1 (fun r => g (markedAt false Γ r p.2 i j)) :=
    congrArg (fun t : ℝ => t / p.1.card) (Finset.sum_congr rfl hr)
  rw [hsum,hx]
  exact ht g hg'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift
