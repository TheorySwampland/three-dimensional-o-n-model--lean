module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Path
import Mathlib.Order.Fin.Basic

/-! A physical run only specifies transitions at the visited widths.
Extend such a family to the indexing convention of the tower. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Tower

variable {b m : ℕ} {c a τ : ℝ} (t : Tower.Path b m c a τ)

theorem decreasing (hb : 1 < b) : StrictAnti t.n := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  rw [t.next i]
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hb (t.positive i.succ)

theorem extend {G : ℕ → Type} [∀ n, Zero (G n)] (hb : 1 < b)
    (f : ∀ i : Fin m, G (t.n i.succ)) :
    ∃ g : ∀ n, G n, ∀ i : Fin m, g (t.n i.succ) = f i := by
  classical
  have ht (n : ℕ) : ∃ y : G n, ∀ (i : Fin m) (h : t.n i.succ = n), (h ▸ f i : G n) = y := by
    by_cases he : ∃ i : Fin m, t.n i.succ = n
    · obtain ⟨i,rfl⟩ := he
      refine ⟨f i,fun j hj => ?_⟩
      have hi : j.succ = i.succ := (decreasing t hb).injective hj
      obtain rfl : j = i := Fin.succ_injective _ hi
      rfl
    exact ⟨0,fun i h => (he ⟨i,h⟩).elim⟩
  exact ⟨fun n => (ht n).choose,fun i => ((ht _).choose_spec i rfl).symm⟩

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
