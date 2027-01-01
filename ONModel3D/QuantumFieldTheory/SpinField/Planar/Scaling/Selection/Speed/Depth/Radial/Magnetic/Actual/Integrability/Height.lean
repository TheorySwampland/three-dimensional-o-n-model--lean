module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
import Mathlib.Tactic.Linarith

/-! Every recentered row in the shortened inversion range
contains a cube of arbitrary subexponential radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Meet
open Weight (actual)
open Real (exp)
open scoped Classical Topology

variable {S R : ℕ → ℕ} {J w a : ℕ → ℝ} {l g : Filter ℕ}
open Green (Slow)
open Taylor (slow_add slow_const)

theorem fit_index (hw : PositiveScale g w) (hj : Common g w J)
    (hs : J ≤ fun s => (cap S s:ℝ)) (hl : l ≤ g) (ha : PositiveScale l a)
    (ho : window a =O[l] fun s => (actual w J s:ℝ))
    (hR : Slow l a (fun s => (R s:ℝ))) :
    ∀ᶠ s in l, ∀ i : ℤ, R s ≤ S (Row.index w J s i) := by
  have ht := (Weight.separation hw hj.nonneg hj.room).2.2
  have he := ho.trans_isLittleO (ht.mono hl)
  have hu := Window.slow_exp ha (slow_add (slow_const ha 1) hR) one_pos
  filter_upwards [hu,he.bound one_pos,(ht.bound one_pos).filter_mono hl,hj.nonneg.filter_mono hl]
    with s hu he ht hn i
  rw [Real.norm_of_nonneg hn,one_mul] at he ht
  rw [one_mul] at hu
  have hv : 1+(R s:ℝ) ≤ exp (cap S s) :=
    hu.trans (Real.exp_le_exp.mpr (((le_abs_self _).trans he).trans (hs s)))
  have h₀ : actual w J s ≤ cap S s :=
    Nat.cast_le.mp (((le_abs_self _).trans ht).trans (hs s))
  unfold Row.index
  split
  · exact (Nat.cast_le (α := ℝ)).mp
      (le_of_add_le_add_left (hv.trans (fits S s i (by omega))))
  have h₁ := fits S s 0 (by simp)
  rw [show move 0 s = s by simp [move]] at h₁
  exact (Nat.cast_le (α := ℝ)).mp (le_of_add_le_add_left (hv.trans h₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
