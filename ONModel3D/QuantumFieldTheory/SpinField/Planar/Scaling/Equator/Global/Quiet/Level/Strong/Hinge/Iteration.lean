module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Size
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The recursive comparison has two oppositely oriented smaller
frames. Iterate at fixed source strength before using the uniform
part of the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Set Filter
open scoped Topology

structure Iteration (E : ℝ → ℝ → ℝ → Prop) (ρ δ l₀ L D : ℝ) : Prop where
  scale : Scale ρ δ l₀
  pos : 0 < L
  mono : ∀ {l w a b}, E l w a → a ≤ b → E l w b
  reserve : ∀ {l s}, Size δ l₀ l s → E l (width l s) (D / s)
  step : ∀ {l s c}, Size δ l₀ l s → E (ρ*l) (width (ρ*l) (4*s)) c →
    E l (width l s) (L * cost l s + 2*c)

namespace Iteration

variable {E : ℝ → ℝ → ℝ → Prop} {ρ δ l₀ L D l s w : ℝ}
    (h : Iteration E ρ δ l₀ L D)

include h

theorem stages (n : ℕ) (hs : Size δ l₀ l s) :
    E l (width l s) (2*L*cost l s + (1/2)^n*(D/s)) := by
  induction n generalizing l s with
  | zero =>
    rw [pow_zero,one_mul]
    exact h.mono (h.reserve hs) (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) hs.cost_pos.le))
  | succ n ih =>
    refine h.mono (h.step hs (ih (hs.next h.scale))) ?_
    have hi := mul_le_mul_of_nonneg_left (hs.drop h.scale) h.pos.le
    have hu : D / (4*s) = D / s / 4 := by rw [div_div,mul_comm s]
    rw [hu,pow_succ]
    linarith only [hi]

theorem finish (hs : Size δ l₀ l s) : E l (width l s) (3*L*cost l s) := by
  have ht : Tendsto (fun n : ℕ => ((1:ℝ)/2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu := ht.mul_const (D/s)
  rw [zero_mul] at hu
  obtain ⟨n,hn⟩ := (hu.eventually_lt_const (mul_pos h.pos hs.cost_pos)).exists
  exact h.mono (h.stages n hs) (by linarith only [hn])

theorem limit (hl : l ∈ Ioc 0 l₀) (hw : 0 < w) (hu : w ≤ δ*l^2) :
    E l w (3*L*(w/l^2 * log (l/w))) := by
  obtain ⟨s,hs,rfl⟩ := h.scale.fit hl hw hu
  rw [← hs.cost_eq]
  exact h.finish hs

end Iteration
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
