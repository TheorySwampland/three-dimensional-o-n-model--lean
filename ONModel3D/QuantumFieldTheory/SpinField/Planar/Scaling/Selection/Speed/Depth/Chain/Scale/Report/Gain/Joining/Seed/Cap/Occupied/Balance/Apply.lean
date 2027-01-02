module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Balance.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Tower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Recover the normalized two-sheet bound on the balanced pressure
tower. Its scalar and number of cells are those on the original domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Critical
open Real (exp)
open Spherical.Pressure (Schedule Prefix Domain Micro Tuned)
open scoped Classical

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type} [Fintype I]
    {a : Schedule} {p : Prefix a} {m n N R K : ℕ} {X H u C Z A M : ℝ}
    {b : Domain V N a.r p.C a.L} {y : ∀ i, V i} {x : F}
    {G : Reference.Observation.Grid m I} {Q : FieldLaw 2} {v : b.Balanced}
    {f : Micro F v.tower G Q}

namespace Path

variable (s : Path b y K u H A)

/-- Test the linear reading of the collar on each joint middle graph
with its two exterior occupation sets. -/
def Tests (n : ℕ) (D : ℝ) : Prop :=
  ∀ c : Cluster (V 0) (b.layer 0), c.Fits s n → ‖c.value (y 0)‖ ≤ D*c.charge

theorem tested (hH : 0 < H) (hM : 0 < M) (hx : ‖y N‖ ≤ a.r+a.r)
    (h : ∀ D > (0:ℝ), s.Tests n D → |X| ≤ D*M) :
    Seam (scalar b.tower y) K N u (terminal H A*(2*M)) n X := by
  have hp : 0 < terminal H A := by unfold terminal; positivity
  by_cases hX : X = 0
  · rw [hX]
    exact Seam.empty (by positivity)
  have h₀ := abs_pos.mpr hX
  have hm : 0 < 2*M := by positivity
  let D := |X|/(2*M)
  have hD : 0 < D := div_pos h₀ hm
  have he : ¬ s.Tests n D := by
    intro he
    have ha := h D hD he
    have hb : D*(2*M) = |X| := div_mul_cancel₀ _ hm.ne'
    linarith only [ha,hb,h₀]
  unfold Tests at he
  push Not at he
  obtain ⟨c,hc,he⟩ := he
  have hn : 0 ≤ c.charge := mul_nonneg hc.1 (Real.exp_pos _).le
  have hy := norm_pos_iff.mp ((mul_nonneg hD.le hn).trans_lt he)
  refine Seam.choose hp.le hc.1 hy (hc.retained hH.le hx) ?_
  unfold D at he
  rw [div_mul_eq_mul_div] at he
  have hd := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hm).mp he).le hp.le
  unfold Cluster.charge at hd
  calc
    _ = terminal H A*(|X| * (c.price*exp c.extra)) := by ring
    _ ≤ terminal H A*(‖c.value (y 0)‖*(2*M)) := hd
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
def balanced (h : Tuned f x y) (hz : G.polynomial Q (f.read x) = Z)
    (hH : 0 < H) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1)
    (hn : (n:ℝ) ≤ C*Energy.volume R) (hM : 0 < M)
    (ht : terminal H A*(2*M) ≤ exp (C*Energy.volume R))
    (hX : ∀ D > (0:ℝ), s.Tests n D → |X| ≤ D*M) :
    Cap.Pairing Z X C R :=
  Pairing.of_tuned h hz (by unfold terminal; positivity) hu hk hn ht
    (s.tested hH hM ((h.bound N le_rfl).1.trans (le_add_of_nonneg_right p.radius.le)) hX)

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
