module

public import ONModel3D.StatisticalMechanics.Cylinder.Local.Origin
import Mathlib.Tactic.Linarith

/-! The neighborhood of small displacements controls one smoothing
level simultaneously for all translations, all group arguments and
all internal types. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local

open Filter MeasureTheory
open Restriction (H)
open Character (haar)
open Model (K)
open scoped InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r n : ℕ} {β ρ ε δ : ℝ}

theorem test_eq (β : ℝ) (r : ℕ) (g : GroupO N) (y : Square L) :
    let μ := Facing.law N L β
    let w := Affinity.vector N L β r
    test β r g y = fun h => ⟪Unitary.U μ β g⁻¹ (-y) w, Unitary.rep μ β h w⟫_ℂ := by
  dsimp only
  funext h
  rw [test, ← Affinity.inner_eq, Unitary.U_shift]

theorem smooth_le (hβ : 0 ≤ β) (hr : 0 < r) (hL : Even L.val) (hR : IsType R)
    (g : GroupO N) (y : Square L) (n : ℕ) {U : Set (H N)} (hU : MeasurableSet U)
    (hδ : 0 ≤ δ) (hu : ∀ h ∈ U, move N L β r h ≤ δ) :
    ‖K R g 1 (test β r g y) -
      K R g (Smoothing.average (Smoothing.kernel N n) R) (test β r g y)‖ ≤
        δ + 2 * ∫ h in Uᶜ, Smoothing.kernel N n h ∂haar (H N) := by
  let μ := Facing.law N L β
  let w := Affinity.vector N L β r
  have hw : ‖w‖ = 1 := Affinity.norm_vector N hβ hL hr
  have hv : ‖Unitary.U μ β g⁻¹ (-y) w‖ ≤ 1 := (Unitary.U_norm _ _ _ _ _).trans_le hw.le
  rw [test_eq]
  exact Regularize.local_bound hR (Unitary.continuous_rep μ β) (Unitary.norm_rep μ β)
    g n hv hw.le hU hδ hu

theorem Input.smoothing (hi : Input N β ρ r) (hβ : 0 ≤ β) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L in Shape.widths, ∀ (d : ℕ+) (R : Action N d),
      IsType R → ∀ (g : GroupO N) (y : Square L),
        ‖K R g 1 (test β r g y) -
          K R g (Smoothing.average (Smoothing.kernel N n) R) (test β r g y)‖ ≤ ε := by
  obtain ⟨U, hu, h1, hm⟩ := hi.near hβ hr (half_pos hε)
  filter_upwards [Smoothing.concentrate hu h1 (show 0 < ε/4 by positivity)] with n hn
  filter_upwards [Shape.even, hm] with L hL hm d R hR g y
  exact (smooth_le hβ hr hL hR g y n hu.measurableSet (half_pos hε).le hm).trans
    (by linarith only [hn])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Local
end
