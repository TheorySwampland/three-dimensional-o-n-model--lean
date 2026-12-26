module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Mirror

/-! The same finite family of shells works for both endpoints and for
every exterior reading whose reflected square has a common bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Cloud (spot)
open Collision.Lower (mean)
open Layers (Lowers LowersAt)
open Vertical (Form Allowed Dyadic marked markedAt target center)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ c ε m n : ℝ} {q : Cycle} {i j : ℕ}

theorem move_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c) (hd : Dyadic c)
    (e : Bool) (hi : LowersAt q ν z Γ c i m) (hj : LowersAt q ν z Γ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Allowed ν z e c K p.2 f →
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

theorem move (h : Selected ν S z μ Δ q) (hc : 0 < c) (hd : Dyadic c)
    (e : Bool) (hi : Lowers q ν z Δ c i m) (hj : Lowers q ν z Δ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in q.spread, ∀ f : Form, Allowed ν z e c K p.2 f →
      |mean p.1 (fun r => f (marked e Δ r p.2 i j)) -
        f (target (spot (center e) p.2) i j m n)| ≤ ε :=
  move_at h.general hc hd e hi hj K hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
