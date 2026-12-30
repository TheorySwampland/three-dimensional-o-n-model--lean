module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Dyadic
import Mathlib.Tactic.Linarith

/-! Sum a family of local representatives in a fixed region.
Each term can use its own inner prediction radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price.Paid

open Real Stress.Fixed
open Insertion (dyadicCost dyadicCost_ge dyadic_add)

variable {I : Finset Site} {a : Site → ℝ} {p K r d : ℝ}

theorem dyadic (hr : 0 < r) (hd : r ≤ d) (hp : 0 < p) (hK : 0 ≤ K) (G : ℝ → Observable)
    (h : ∀ u v : ℝ, r ≤ u → u ≤ v → v ≤ d → v ≤ 2*u → Paid I a (G u-G v) (K*v^p)) :
    Paid I a (G r-G d) (K * dyadicCost p * d^p) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/r) one_lt_two
  rw [div_lt_iff₀ hr] at hn
  have hc := dyadicCost_ge hp
  induction n generalizing d with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact (hn.not_ge hd).elim
  | succ n ih =>
    have h₀ := hr.trans_le hd
    rcases le_or_gt d (2*r) with hu | hu
    · exact (h r d le_rfl hd le_rfl hu).mono (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hK hc) (rpow_nonneg h₀.le _))
    have hu' : d/2 ≤ d := by linarith only [h₀]
    have hs : r ≤ d/2 := by linarith only [hu]
    have hn' : d/2 < 2^n * r := by
      rw [pow_succ] at hn
      linarith only [hn]
    have hi := ih hs (fun x y hx hy hv => h x y hx hy (hv.trans hu')) hn'
    have he := h (d/2) d hs hu' le_rfl (by linarith)
    exact (hi.trans he).mono (dyadic_add hp h₀ K).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price.Paid
