module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass the support allowance to the union of all child atoms,
including scalar clusters with overlapping graph supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

open Translation.Vacuum

variable {u v : Finset (Object (Cell (n*b)))} {s t : Finset (Cell n)}


variable {J : Type} {hb : 0 < b}


open Real (exp)
variable {k : ℕ} {C D : ℝ}

def rate {X : Type} (k : ℕ) (t : Finset X) := k * t.card

structure Price (n b : ℕ) (ha : 0 ≤ A) (hb : 0 < b) (k : ℕ) (C D : ℝ) : Prop where
  spare : C+2 ≤ k
  support : ∀ t : Finset (Cell (n*b)), (contact (n*b) A ha).Connected t →
    (4*(k:ℝ)+2)*(t.image (Cell.parent hb)).card + (C+2)*t.card ≤ (k:ℝ)*t.card+D

theorem price (ha : 0 ≤ A) (hk : 0 < k) (hc : 8*(C+2) ≤ 4*(k:ℝ)) :
    ∃ D ≥ (0:ℝ), ∀ᶠ b : ℕ in Filter.atTop, ∀ n > 0, ∀ hb : 0 < b, Price n b ha hb k C D := by
  obtain ⟨D,hd,h⟩ := Projection.Price.grid ha (by positivity : 0 < 4*(k:ℝ)) hc
  refine ⟨D,hd,?_⟩
  filter_upwards [h] with b h n hn hb
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) k],fun t ht => ?_⟩
  have he := h n hn hb t ht _ (Subset.refl _)
  linarith only [he]

theorem degree_mul {X : Type} (k : ℕ) (i : Object X) :
    Fusion.degree (rate k) i = k * Fusion.degree Finset.card i := by
  rcases i with i|t
  · rfl
  exact (mul_sum t Finset.card k).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
