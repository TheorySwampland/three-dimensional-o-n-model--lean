module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Expense

/-! Read the registered support after all insertions. One can subdivide the spare width afresh for each total degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

structure Recipe (V G H : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] where
  seed : FormalMultilinearSeries ℝ V G
  run : ℕ → Operation G
  read : ℕ → ℕ → G →L[ℝ] H

namespace Recipe

open Finset

variable (R : Recipe V G H)

def term (n l k : ℕ) : V [×l]→L[ℝ] H :=
  ((-1:ℝ)^k / k.factorial) • (R.read n k).compContinuousMultilinearMap
    ((R.run n).jet (R.seed l) k (n-l-k))

def row (n : ℕ) : FormalMultilinearSeries ℝ V H :=
  fun l => ∑ k ∈ range (n-l+1), R.term n l k

def series : FormalMultilinearSeries ℝ (ℝ × V) H := collect R.row

theorem row_eval (n l : ℕ) (v : Fin l → V) :
    R.row n l v = ∑ k ∈ range (n-l+1), ((-1:ℝ)^k / k.factorial) • R.read n k
      ((R.run n).jet (R.seed l) k (n-l-k) v) := by
  rw [row,_root_.sum_apply]
  rfl

theorem series_eval (n : ℕ) (t : ℝ) (v : V) :
    R.series n (fun _ => (t,v)) = ∑ l ∈ range (n+1), t^(n-l) •
      ∑ k ∈ range (n-l+1), ((-1:ℝ)^k / k.factorial) • R.read n k
        ((R.run n).jet (R.seed l) k (n-l-k) (fun _ => v)) := by
  rw [series,collect_eval]
  simp only [row_eval]

theorem series_axis (n : ℕ) (v : V) :
    R.series n (fun _ => (0,v)) = R.read n 0 (R.seed n (fun _ => v)) := by
  rw [series,collect_axis,row_eval,Nat.sub_self,sum_range_one,Nat.sub_zero,
    Operation.jet_origin,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]

structure Register (h : ℕ) (cut : ℕ → Submodule ℝ G) : Prop where
  seed : ∀ l x, R.seed l x ∈ cut l
  step : ∀ n, (R.run n).Local cut
  read : ∀ n k j, j < h → ∀ x ∈ cut j, R.read n k x = 0

variable {R} {cut : ℕ → Submodule ℝ G} {h : ℕ}

theorem Register.vanish (a : R.Register h cut) (hl : l+k < h) (n : ℕ) :
    R.term n l k = 0 := by
  ext1 v
  change ((-1:ℝ)^k / k.factorial) • R.read n k
    ((R.run n).jet (R.seed l) k (n-l-k) v) = 0
  rw [a.read n k _ hl _ ((R.run n).jet_mem (a.step n) _ _ _ v (a.seed _ _)),smul_zero]

theorem Register.order (a : R.Register h cut) (hn : n < h) : R.series n = 0 := by
  refine collect_zero fun l hl => sum_eq_zero fun k hk => ?_
  exact a.vanish (by have := mem_range.mp hk; omega) n

end Recipe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
