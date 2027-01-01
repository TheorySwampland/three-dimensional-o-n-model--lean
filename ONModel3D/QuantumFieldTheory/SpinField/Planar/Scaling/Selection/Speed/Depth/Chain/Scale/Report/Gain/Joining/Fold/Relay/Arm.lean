module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Progress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Rated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Estimate the uncut head and each retained arm using a common final measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {l : ℕ} {H K : ℝ}
namespace Route
variable (h : Route S d n)
    (ho : Rated S d (h.panel n) O l K H)

include ho

theorem pairing {f : (h.panel i).I → Direction} (hi : i ≤ n) (hm : m+(n-i) ≤ d.m)
    (hf : (h.panel i).Tracked S d m X f)
    (hz : (h.panel i).charge.mass d.k d.r f ≤ z) :
    testNorm l d.r (S.law.law (O*S.transfer i n X)) ≤ K*d.total z (n-i) + 2*H*d.ξ := by
  obtain ⟨g,hg,ha⟩ := h.run hf hz hi hm
  exact (ho.apply hm hg).trans (add_le_add
    (mul_le_mul_of_nonneg_left ha ho.local_nonneg) le_rfl)

theorem retained (hn : n ≤ d.m) (hi : i < n) (a : κ) :
    testNorm l d.r (S.arm O i n a) ≤ K*d.total d.u.M (n-(i+1)) + 2*H*d.ξ := by
  obtain ⟨f,hf,hb⟩ := (h.stage i hi).seed a
  exact h.pairing ho hi (by omega) hf hb

theorem bridge (hn : n ≤ d.m) (hi : i < n) (b : κ) :
    testNorm l d.r (S.bridge O i n b) ≤
      Fintype.card κ * ((K*d.total d.u.M (n-(i+1)) + 2*H*d.ξ)*5) := by
  rw [System.bridge,← nsmul_eq_mul,← card_univ,← sum_const]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun a _ => (map_mul_le_mul ..).trans ?_)
  have hx := h.retained ho hn hi a
  have hy := (test_le ho.order _ _).trans ((h.stage i hi).inverse a b)
  exact mul_le_mul hx hy (apply_nonneg ..) ((apply_nonneg ..).trans hx)

end Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
