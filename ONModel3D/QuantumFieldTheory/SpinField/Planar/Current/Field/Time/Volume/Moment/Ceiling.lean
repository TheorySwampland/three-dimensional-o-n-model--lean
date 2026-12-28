module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Grain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Linear

/-! Charge all nearby marks to the continuous ceiling. First sum
the disjoint tile masses at one endpoint, then absorb the cardinality
of the terminal window with the chosen clock threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep tile tiles)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain state)
open Relative.Probe (frame base)
open Relative (duration duration_pos block)
open Twist.Row

variable {S : Arrival} {k i n m M : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ρ C κ : ℝ} {b : Site}

theorem Intact.response (u : Intact S k) :
    (∑ b ∈ box (3*2^k), Bridge.response S.graph S.q S.a (S.P b)) ≤ S.row k := by
  rw [← u.mass, Relative.mass]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg u.inside
    (fun _ _ _ => show 0 ≤ Relative.incoming (law S) _ from measureReal_nonneg))
  exact le_of_eq (Finset.sum_congr rfl fun x _ =>
    (Bridge.Marked.law_real S.graph S.a (S.P x) u.nonneg).symm)

theorem Grain.endpoint (h : Grain ν ρ M C S k) (u : Intact S k)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hn : i+n = 5+k)
    (hκ : 0 < κ) (hb : b ∈ frame S.o k) :
    see S.graph S.q S.a (S.P b) (ceiling S.q S.P (base S.o k) i n M κ) ≤
      Bridge.response S.graph S.q S.a (S.P b) * (27*κ) +
        (κ^(M-1))⁻¹ * (C * Relative.scale ν ρ M i * S.row k) := by
  let F := fun g r => Label.clock S.q (tile (base S.o k) i g) S.P r ^ M
  have hf (g) : Continuous (F g) := (Label.continuous_clock _ _ _).pow M
  have hs := continuous_finsetSum (tiles n) (fun g _ => hf g)
  unfold ceiling
  rw [Label.Moment.see_add S.graph S.a (S.P b)
    (F := fun _ => 27*κ) (H := fun r => (κ^(M-1))⁻¹ * ∑ g ∈ tiles n, F g r)
    u.nonneg continuous_const (continuous_const.mul hs),
    Bridge.Chain.see_const S.graph u.nonneg, Bridge.Chain.see_mul,
    Bridge.Chain.see_sum S.graph u.nonneg _ _ _ hf]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.sum_cells u hν hC hn hb)
    (by positivity))

theorem Grain.near (h : Grain ν ρ M C S k) (u : Intact S k)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hm : 1 ≤ m) (hM : m ≤ M)
    (hi : i ≤ k) :
    ∃ H : (S.I → ℝ) → ℝ, Local S.q (box (3*2^k)) S.P (2^i) H ∧
      (∑ b ∈ box (3*2^k), see S.graph S.q S.a (S.P b) H) ≤
        (27 + ((2:ℝ)^5)^3 * C) * factor k i m * duration ν ρ i * S.row k := by
  let n := 5+k-i
  let κ := factor k i m * duration ν ρ i
  have hκ : 0 < κ := mul_pos (factor_pos _ _ _) (duration_pos hν _ _)
  have hn : i+n = 5+k := by unfold n; omega
  have hd : box (3*2^k) ⊆ block (base S.o k) (i+n) := by rw [hn]; exact u.inside
  refine ⟨_,Volume.near le_rfl hd (hm.trans hM) hκ,?_⟩
  refine (Finset.sum_le_sum fun b hb =>
    h.endpoint u hν hC hn hκ (u.inside hb)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hg := mul_le_mul_of_nonneg_right (u.cut hν ρ hi hm hM)
    (mul_nonneg hC.le (row_nonneg S k))
  have hs := mul_le_mul_of_nonneg_right u.response
    (by positivity : 0 ≤ 27 * κ)
  exact le_trans (le_of_eq (by ring)) ((add_le_add hs hg).trans_eq (by unfold κ; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
