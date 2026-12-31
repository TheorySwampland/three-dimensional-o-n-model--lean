module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Jet

/-! Summing the letters before a derivative or after it gives the
same unmarked jet, including the coefficients coming from the
explicit parameter dependence of the inactive letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}

abbrev Inputs (V G : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] := ∀ l : ℕ, ℕ → V [×l]→L[ℝ] G

variable {ι : Type} [Fintype ι] {P : ι → Inputs V G} {R : Recipe V G H}

def Clears (P : ι → Inputs V G) (R : Recipe V G H) : Prop :=
  ∀ l m (v : Fin l → V), ∑ i, P i l m v = if m = 0 then R.seed l v else 0

theorem Clears.jet_sum (h : Clears P R) (D : Operation G) (l k m : ℕ) (v : Fin l → V) :
    ∑ i, jet D (P i l) k m v = D.jet (R.seed l) k m v := by
  induction k generalizing m with
  | zero =>
    simp only [jet,Operation.jet]
    rw [h l m v]
    split <;> rfl
  | succ k ih =>
    simp only [next,Operation.jet_successor,sum_add_distrib,← smul_sum,← map_sum,ih]
    refine congrArg₂ (· + ·) rfl ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← map_sum,ih]

def term (R : Recipe V G H) (P : Inputs V G) (n l k : ℕ) : V [×l]→L[ℝ] H :=
  ((-1:ℝ)^k / k.factorial) • (R.read n k).compContinuousMultilinearMap
    (jet (R.run n) (P l) k (n-l-k))

def row (R : Recipe V G H) (P : Inputs V G) (n : ℕ) : FormalMultilinearSeries ℝ V H :=
  fun l => ∑ k ∈ range (n-l+1), term R P n l k

def series (R : Recipe V G H) (P : Inputs V G) : FormalMultilinearSeries ℝ (ℝ × V) H :=
  Acceleration.Start.collect (row R P)

theorem row_eval (R : Recipe V G H) (P : Inputs V G) (n l : ℕ) (v : Fin l → V) :
    row R P n l v = ∑ k ∈ range (n-l+1), ((-1:ℝ)^k / k.factorial) •
      R.read n k (jet (R.run n) (P l) k (n-l-k) v) := by
  rw [row,_root_.sum_apply]
  refine sum_congr rfl fun _ _ => ?_
  rw [term,_root_.smul_apply]
  rfl

theorem Clears.row_sum (h : Clears P R) (n l : ℕ) (v : Fin l → V) :
    ∑ i, row R (P i) n l v = R.row n l v := by
  simp only [row_eval,Recipe.row_eval]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← smul_sum,← map_sum,h.jet_sum]

theorem Clears.series_sum (h : Clears P R) (n : ℕ) (t : ℝ) (v : V) :
    ∑ i, series R (P i) n (fun _ => (t,v)) = R.series n (fun _ => (t,v)) := by
  simp only [series,Recipe.series,Acceleration.Start.collect_eval]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← smul_sum,h.row_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
