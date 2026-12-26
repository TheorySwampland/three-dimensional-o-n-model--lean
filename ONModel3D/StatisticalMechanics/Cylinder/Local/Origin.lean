module

public import ONModel3D.StatisticalMechanics.Cylinder.Local.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Estimate
import Mathlib.Tactic.Linarith

/-! At the origin the limiting stabilizer coefficient is continuous
and equals one at the identity. Its real part controls the displacement
of the unit affinity vector uniformly on a neighborhood of the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open Model (K)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {β ρ ε δ : ℝ}

def origin (r : ℕ) (h : H N) : ℂ :=
  (Real.exp (-(Shape.d N * Shape.B r)) : ℂ) * Fock.partition r (fun _ => 1) h

theorem continuous_origin (N : ℕ+) (hr : 0 < r) :
    Continuous (origin (N := N) r) :=
  continuous_const.mul (Fock.continuous_partition hr rfl (by simp) (by simp) N)

theorem origin_one (N : ℕ+) (hr : 0 < r) : origin r (1 : H N) = 1 := by
  rw [origin, Fock.partition_one N hr, ← Complex.ofReal_mul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, Complex.ofReal_one]

theorem Input.origin_limit (hi : Input N β ρ r) (hε : 0 < ε) :
    ∀ᶠ L in Shape.widths, ∀ h : H N,
      |Affinity.I β r h.val (0 : Square L) - (origin r h).re| < ε := by
  filter_upwards [hi 1 one_pos ε hε] with L hL h
  have he := hL 0 (by simp) h 0
  rw [turn_zero, one_mul, factor_zero, Fock.translation_origin] at he
  exact (Complex.abs_re_le_norm _).trans_lt he

def move (N L : ℕ+) (β : ℝ) (r : ℕ) (h : H N) :=
  let w := Affinity.vector N L β r
  ‖w - Unitary.rep (Facing.law N L β) β h w‖

theorem move_sq (hβ : 0 ≤ β) (hr : 0 < r) (hL : Even L.val) (h : H N) :
    move N L β r h ^ 2 = 2 - 2 * Affinity.I β r h.val (0 : Square L) := by
  rw [move, Regularize.displacement (Unitary.norm_rep _ _) (Affinity.norm_vector N hβ hL hr),
    Unitary.rep_apply, Affinity.inner_eq, Complex.ofReal_re]

theorem Input.near (hi : Input N β ρ r) (hβ : 0 ≤ β) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ U : Set (H N), IsOpen U ∧ 1 ∈ U ∧
      ∀ᶠ L in Shape.widths, ∀ h ∈ U, move N L β r h ≤ δ := by
  let U := {h : H N | 1 - δ^2/4 < (origin r h).re}
  have hu : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_origin N hr))
  have h1 : (1 : H N) ∈ U := by
    change 1 - δ^2/4 < (origin r (1 : H N)).re
    rw [origin_one N hr, Complex.one_re]
    exact sub_lt_self _ (by positivity)
  refine ⟨U, hu, h1, ?_⟩
  filter_upwards [Shape.even, hi.origin_limit (show 0 < δ^2/4 by positivity)] with L hL he h hh
  change 1 - δ^2/4 < (origin r h).re at hh
  refine le_of_sq_le_sq ?_ hδ.le
  rw [move_sq hβ hr hL h]
  linarith only [hh, (abs_lt.mp (he h)).1]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local
end
