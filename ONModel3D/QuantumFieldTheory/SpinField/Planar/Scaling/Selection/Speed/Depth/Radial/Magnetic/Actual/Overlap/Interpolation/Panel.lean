module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Statement
import Mathlib.Tactic.Positivity

/-! The common panel contains every tested cylinder. One extra scale power
pays the polynomial growth of any fixed dual moment budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation

open Filter Reference Real
open Meet (PositiveScale)
open Ancestor.Shift.Scale (Rapid radius constant bounded_radius)
open Reverse (lift Cost)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {l : Filter ℕ} {a y : ℕ → ℝ} {S : ℕ → ℕ}
    {k d m n s u v : ℕ} {q : Letters A} {α : ℝ}

theorem panel (ha : PositiveScale l a) (hy : PositiveScale l y)
    (hp : Rapid l a y) (hs : Wide l y S) (B d : ℕ) :
    ∀ᶠ s in l, radius a B s ≤ S s ∧ y s * (1+(radius a B s:ℝ))^d ≤ 1 := by
  have hb := bounded_radius ha B
  have ht := hp.mul ((constant ha zero_le_one).add hb ha |>.pow d)
  filter_upwards [hy.pos,hs.payment hy 1 1,hp.mul hb 0 le_rfl,ht 0 le_rfl]
    with s he hu hv hw
  simp only [pow_one,zero_mul,neg_zero,exp_zero] at hu hv hw
  exact ⟨Nat.cast_le.mp (le_of_mul_le_mul_left (hv.2.trans hu) he),hw.2⟩

theorem tested {F : Reverse.Row A u} {G : Reverse.Row A v}
    (hu : s ≤ u) (hv : s ≤ v)
    (h : Cost q k d (α^(n+1)) (F.comp (lift hu) - G.comp (lift hv)))
    (ha : 0 < α) (hd : α * (1+(m:ℝ))^d ≤ 1) (hm : m ≤ s)
    (f : Reverse.Test A m) (hf : ∀ x, |f x| ≤ 1) :
    |Window.evaluate m f (Reverse.extend F) - Window.evaluate m f (Reverse.extend G)| ≤ α^n := by
  have he := h.bound m hm f
  have hb := he.trans (mul_le_of_le_one_right (by positivity)
    (Reverse.normAt_bound _ _ zero_le_one hf))
  rw [pow_succ,mul_assoc] at hb
  change |Reverse.extend F ((Test.tests A).expand (box m) f) -
    Reverse.extend G ((Test.tests A).expand (box m) f)| ≤ _
  rw [Reverse.extend_apply,Reverse.extend_apply,Reverse.crop_local (hm.trans hu),
    Reverse.crop_local (hm.trans hv)]
  exact hb.trans (mul_le_of_le_one_right (by positivity) hd)

theorem restrict (ha : 0 < α) (hd : α * (1+(n:ℝ))^d ≤ 1) (hm : m ≤ n) :
    α * (1+(m:ℝ))^d ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (Nat.cast_le.mpr hm) _) _) ha.le).trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation
end
