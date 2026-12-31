module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Link

/-! The two annuli and the two positive floors have fixed
constants. The cost of a private history depends on the length
of its list, independently of the letters and transition tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Real (log)

/-- Common parameters for one type of trial step. -/
structure Bounds where
  j : ℕ
  base : ℕ
  κ : ℝ
  δ : ℝ
  r : ℝ
  T : ℝ
  c : ℝ
  C : ℝ
  letter : 0 < κ
  kernel : 0 < δ
  rate_pos : 0 < r
  region : 0 ≤ T
  terminal : 0 < c
  shield : 0 ≤ C

namespace Bounds

variable (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (m s : ℕ)

def depth := max 1 a.base

def floor := Tile.floor A U m a.κ a.δ

theorem floor_pos : 0 < a.floor A U m := Tile.floor_pos a.letter a.kernel

def height := size s a.δ (a.floor A U m)

omit [Nonempty A] [Nonempty U] in
theorem height_pos : 0 < a.height A U m s := size_pos _ _ _

def fee : ℝ :=
  Classical.choose (charge_prices s (a.floor_pos A U m) a.rate_pos a.region)

theorem fee_nonneg : 0 ≤ a.fee A U m s :=
  (Classical.choose_spec (charge_prices s (a.floor_pos A U m) a.rate_pos a.region)).1

theorem fee_bound (L : ℕ) :
    s*((a.floor A U m)⁻¹*(a.T*(1+(L:ℝ))^3*exp (-(a.r*L)))) ≤
      a.fee A U m s*exp (-(a.r/2*L)) :=
  (Classical.choose_spec (charge_prices s (a.floor_pos A U m) a.rate_pos a.region)).2 L

def decay (k : ℕ) := slope k a.c (a.r/2)

theorem decay_pos {k : ℕ} (hk : 0 < k) : 0 < a.decay k :=
  slope_pos hk a.terminal (half_pos a.rate_pos)

def amount (k : ℕ) :=
  allowance a.depth k (a.height A U m s) a.c a.C (a.r/2) (a.fee A U m s)

theorem amount_pos (k : ℕ) : 0 < a.amount A U m s k := by
  have hm := a.height_pos A U m s
  exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (hm.trans_le (cost_bound hm a.shield (a.fee_nonneg A U m s)))

def settings {d e : ℝ} (hd : 0 < d) (he : 0 < e) (D E : ℝ) : Trial.Settings :=
  Tile.setting A U m s a.j a.depth a.T
    (price m s D (a.fee A U m s) e E |log a.δ| (a.floor A U m))
    a.letter a.kernel a.rate_pos (Projection.rate_pos hd (half_pos a.rate_pos) he)

end Bounds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
