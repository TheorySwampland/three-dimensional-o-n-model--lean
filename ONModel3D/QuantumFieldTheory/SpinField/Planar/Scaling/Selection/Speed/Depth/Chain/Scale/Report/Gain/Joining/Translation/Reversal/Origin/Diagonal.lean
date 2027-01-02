module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Cancel
import Mathlib.Tactic.Ring

/-! Collect the paired coefficients and then sum in the physical order. The common vacuum multiplies the terminal observation once, regardless of its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

theorem pair_diagonal (ha : Summable (diagonals T η x t)) :
    HasSum (collected T η x t) (∑' p, diagonals T η x t p) := by
  have hf := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr ha.hasSum
  refine hf.sigma (fun n => ?_)
  rw [collected,← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => t^j * (t^i*N.eval W (x i) (T η j))),← sum_finset_coe]
  exact hasSum_fintype _

theorem pair_series (ha : Summable (diagonals T η x t)) :
    HasSum (fun i => t^i * series T η (x i) t) (∑' p, diagonals T η x t p) := by
  have h : HasSum (fun i => ∑' j, diagonals T η x t (i,j)) (∑' p, diagonals T η x t p) := by
    rw [ha.tsum_prod]
    exact ha.prod.hasSum
  refine h.congr_fun fun i => ?_
  rw [series,← tsum_mul_left]
  exact tsum_congr fun j => by simp only [diagonals]; ring

theorem paired_sum (hd : D.closed) (hs : D.Scaled T) (hv : D.Velocity T)
    (hx : HasSum (fun n => t^n * N.eval _ (x n) (T θ 0)) z)
    (ha : Summable (diagonals T η (D.reverse x) t))
    (f : Table.Map W)
    (he : ∀ n, continuation T η (D.reverse x n) t = α * ↑(N.eval _ (D.reverse x n) f)) :
    HasSum (fun n => α * ↑(t^n * N.eval _ (D.reverse x n) f)) (z:ℂ) := by
  have hz := (pair_diagonal ha).unique (before_sum hd hs hv hx)
  have hr := pair_series ha
  rw [hz] at hr
  refine (Complex.hasSum_ofReal.mpr hr).congr_fun fun n => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← continuation_real,he,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
