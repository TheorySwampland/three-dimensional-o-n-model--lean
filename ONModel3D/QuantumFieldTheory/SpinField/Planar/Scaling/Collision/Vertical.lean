module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror

/-! The same finite family of shells works for both endpoints and for
every exterior reading whose reflected square has a common bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter
open Cloud (spot)
open Collision.Lower (Lowers spread mean)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ c ε m n : ℝ} {b : ℕ → ℝ} {i j : ℕ}

theorem move (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) (hc : 0 < c) (hd : Dyadic c)
    (e : Bool) (hi : Lowers ν z Δ c i m) (hj : Lowers ν z Δ c j n)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in spread, ∀ f : Form, Allowed ν z e c K p.2 f →
      |mean p.1 (fun r => f (marked e Δ r p.2 i j)) -
        f (target (spot (center e) p.2) i j m n)| ≤ ε := by
  filter_upwards [mirror_read h.toRegular hd K e i j m n,mark_transfer h hg hu hb hc hi hj K hε]
    with p he ht f hf
  obtain ⟨g,hg',hx,hr⟩ := he f hf
  have hsum : mean p.1 (fun r => f (marked e Δ r p.2 i j)) =
      mean p.1 (fun r => g (marked false Δ r p.2 i j)) :=
    congrArg (fun t : ℝ => t / p.1.card) (Finset.sum_congr rfl hr)
  rw [hsum,hx]
  exact ht g hg'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
