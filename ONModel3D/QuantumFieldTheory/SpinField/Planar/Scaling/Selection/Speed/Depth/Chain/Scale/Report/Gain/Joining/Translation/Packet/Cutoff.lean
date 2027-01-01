module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.CutPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A fixed positive fraction of the smaller depth suffices, chosen after the desired number of coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Real (log exp)
variable {N' L : ℕ} {τ γ : ℝ}

structure Cutoff (C d c γ : ℝ) (q : ℕ) : Prop where
  count : 0 < q
  rate : 0 < γ
  early : γ ≤ d/2
  late : γ*q ≤ c/4
  cost : log C ≤ d/2*q

variable {q : ℕ}

theorem pick_cutoff (C : ℝ) (hd : 0 < d) (hc : 0 < c) :
    ∃ (q : ℕ) (γ : ℝ), Cutoff C d c γ q := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 0 (log C / (d/2)))
  have hp : 0 < (q:ℝ) := (le_max_left ..).trans_lt hq
  refine ⟨q,min (d/2) (c/4/q),Nat.cast_pos.mp hp,by positivity,min_le_left ..,?_,?_⟩
  · exact (le_div_iff₀ hp).mp (min_le_right ..)
  exact (div_le_iff₀' (half_pos hd)).mp ((le_max_right ..).trans hq.le)

theorem Cutoff.bound (h : Cutoff C d c γ q) (hC : 1 ≤ C) (N : ℕ) :
    C ^ (N/q/4) * exp (-d*N) ≤ exp (-γ*N) := by
  have hd : 0 < d := by linarith only [h.rate,h.early]
  have hp := zero_lt_one.trans_le hC
  have hn : (q:ℝ)*(↑(N/q/4):ℝ) ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_left q (Nat.div_le_self (N/q) 4)).trans (Nat.mul_div_le N q)
  rw [← Real.exp_log hp,← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h.cost (Nat.cast_nonneg (α := ℝ) (N/q/4)),
    mul_le_mul_of_nonneg_left hn (half_pos hd).le,
    mul_le_mul_of_nonneg_right h.early (Nat.cast_nonneg (α := ℝ) N)]

theorem Cutoff.tail (h : Cutoff C d c γ q) (hN : q ≤ N) :
    exp (-(c/2)*(N/q : ℕ)) ≤ exp (-γ*N) := by
  have hp := h.count
  have hh : 1 ≤ N/q := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hN)
  have ht : N < (N/q+1)*q := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hn : (N:ℝ) ≤ ((N/q:ℕ):ℝ) * 2 * q := by
    exact_mod_cast ht.le.trans (Nat.mul_le_mul_right q (by omega : N/q+1 ≤ N/q*2))
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hn h.rate.le,
    mul_le_mul_of_nonneg_right h.late (Nat.cast_nonneg (α := ℝ) (N/q))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
