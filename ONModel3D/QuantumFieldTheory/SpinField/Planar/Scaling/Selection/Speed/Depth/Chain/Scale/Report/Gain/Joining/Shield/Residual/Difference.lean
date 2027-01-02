module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Reading
import Mathlib.Tactic.Positivity

/-! Charge one comparison at the actual terminal price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct


open Reference Finset
open Acceleration.Register
open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value capacity
  grid seedRegister firstRegister remaining)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open Attach (starts sumRate)
open scoped Classical Topology
open Real (exp log)
open Filter Metric

variable {m j n N k : ℕ} {H r u δ s B c v κ C y : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site}
    {w : ℕ → Finset Site → ℂ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ}

open Shield.Frontier.Letter
open Physical.Stationary.Measured (Resolved)
open Initial (cap)

omit [Fintype A] [Nonempty A] in
theorem Bill.difference {x R : ℝ} {d : ℕ}
    (h : Bill m H U N Z M t g f w κ v B y)
    (geo : Geometry m H r u δ) (hy : 1 ≤ y) (hb : 0 ≤ B) (hm : M.card ≤ k)
    (hv : 2*capacity H*v ≤ R) (hs : y*R ≤ 1)
    (hx : x = (evaluate t f Z.zone / evaluate t g Z.zone).re) :
    y*|x-(f ∅).re| ≤ B*exp ((initialRate (y*R) d + R*y)*k) := by
  have hy₀ := zero_le_one.trans hy
  have hr : 0 ≤ R := (mul_nonneg (by positivity) h.positive).trans hv
  have ha := (Attach.sumRate_le (mul_nonneg hy₀ h.positive) (capacity H) (N+1)).trans
    (show 2*capacity H*(y*v) ≤ y*R from (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hv hy₀))
  have hp := (h.paid geo hy hb hm (ha.trans hs)).bound hy hb
  have hμ := multiplier_pos
  rw [hx,← Complex.sub_re]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hy₀).trans (hp.2.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hb
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_comm R y]
  exact ha.trans (le_add_of_nonneg_left (by unfold initialRate; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
