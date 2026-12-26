module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Source

/-! The support required for the time window, and the neighboring sites on
which the size of the induced magnetization is tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak.Trial

open PhaseDiagram.Threshold (Side Cube)
open Window (radius level)
open Annulus (width)
open Parameter (ε v)

variable {N : ℕ+} {β s : ℝ} {n a : ℕ} {L : Side} (P : Trial N β s n a L)

theorem field_range (z : ZMod L.val) :
    0 ≤ (v s • P.b) z ∧ (v s • P.b) z ≤ 1 := by
  rw [Pi.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg P.scale.v_pos.le (P.nonneg z),
    (mul_le_mul P.scale.v_le (P.weight z).2 (P.nonneg z) zero_le_one).trans_eq (one_mul _)⟩

theorem slope (z : ZMod L.val) : |P.φ (z+1) - P.φ z| ≤ 1 := by
  have := P.nz
  exact Profile.ramp_slope P.period a (width s) z

theorem active (x : Cube L) (z : ZMod L.val) (h : P.φ (z+1) ≠ P.φ z)
    (hx : level (x 0-z) ≤ 3*n+2) : x ∈ P.inner := by
  have := P.nz
  exact Profile.strip_active P.period P.scale.width_pos.le (P.scale.band a P.lower P.upper)
    x z h hx

theorem neighbor (x : Cube L) (hx : x ∈ P.inner) (y : Cube L) (hy : radius (y-x) ≤ 1) :
    y ∈ P.outer := by
  have := P.nz
  exact Profile.strip_step P.period a x hx y hy

theorem inner_subset : P.inner ⊆ P.outer :=
  fun x hx => P.neighbor x hx x (by simp)

theorem weight_inner {x : Cube L} (hx : x ∈ P.inner) : P.weightAt x = ε s :=
  P.weight_near (P.inner_subset hx) x (by simpa using P.a_pos)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak.Trial
end
