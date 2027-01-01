module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Fare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the joint comparison against the actual signed menu weights.
The loss depends only on the common menu constants and not on the
location of the cut or the resolution of the alphabet. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu

open Finset PowerSeries WordJet
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site}
    {Q : Model (↥S → A)} {L R : Menu (↥S → A)} {k : ℕ} {r δ η K H ε : ℝ}

set_option maxHeartbeats 700000 in
theorem Bound.product (hl : L.Bound k r ε K H) (hr : R.Bound k r ε K H)
    (h : ∀ i j, Q.Faithful ((L.p i).join (R.p j)) k r δ η) (hd : 0 ≤ δ)
    (he : η ≤ δ) (hε : 0 ≤ ε) (hH : 0 ≤ H) :
    testNorm k r (Q.law (L.value * R.value) - C (Q.mass (L.observed * R.observed))) ≤
      H*(H*(δ*(K*K) + δ*(K*K) + (ε*K+K*ε))) := by
  have hK := zero_le_one.trans hl.cap
  have hk := mul_nonneg hK hK
  have hp : 0 ≤ δ*(K*K) + δ*(K*K) + (ε*K+K*ε) := by positivity
  rw [difference]
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun i _ => ?_)
    (hl.weight (mul_nonneg hH hp)))
  refine (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg ..))
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun j _ => ?_) (hr.weight hp))
  refine (map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg ..))
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hk)) le_rfl)
  refine comparison (h i j) hd hk _ _ (fun y => ?_) (fun y => ?_)
  · exact (map_mul_le_mul _ _ _).trans
      (mul_le_mul (hl.price i y.1) (hr.price j y.2) (apply_nonneg ..) hK)
  exact pair_cost _ _ _ _ (hl.price i y.1) (hr.price j y.2) (hl.scalar i y.1)
    (hl.change i y.1) (hr.change j y.2)

omit [Fintype A] in
theorem Bound.relax (h : L.Bound k r ε K H) (he : ε ≤ δ) : L.Bound k r δ K H :=
  ⟨h.total,h.cap,h.scalar,h.price,fun _ _ => (h.change _ _).trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Menu
