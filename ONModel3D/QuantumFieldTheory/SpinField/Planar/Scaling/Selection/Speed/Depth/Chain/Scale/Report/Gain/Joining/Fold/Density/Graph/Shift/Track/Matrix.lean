module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Taylor

/-! On a Taylor diagonal the complete column product is the ordinary matrix product over real power series. This identity does not require a common radius for the measured coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move PowerSeries WordJet
open Reconcile.Projection (capture coeff_jet capture_inverse jet_linear)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Op" => (κ → ℝ) →L[ℝ] κ → ℝ

def matrix (P : Family ℕ X (Op)) (s : ℕ) (x : X) : Matrix κ κ Direction :=
  Matrix.of fun i j => PowerSeries.mk fun n => Flow.entry i j (P s n fun _ => x)

theorem element (P : Family ℕ X (Op)) (s : ℕ) (x : X) (n : ℕ) (i j : κ) :
    coeff n (matrix P s x i j) = Flow.entry i j (P s n fun _ => x) := by
  rw [matrix,Matrix.of_apply,coeff_mk]

theorem matrix_product (P Q : Family ℕ X (Op)) (s : ℕ) (x : X) :
    matrix (P ⋄ Q) s x = matrix P s x * matrix Q s x := by
  ext i j n
  rw [element,Series.chain,Series.diag,map_sum,Matrix.mul_apply,map_sum]
  simp only [ContinuousLinearMap.compL_apply,Flow.entry_comp,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,element]
  exact Finset.sum_comm

theorem matrix_one (κ : Type) [Fintype κ] (s : ℕ) (x : X) :
    matrix (Series.identity ℕ X (κ → ℝ)) s x = 1 := by
  ext i j n
  rw [element,Matrix.one_apply]
  cases n with
  | zero =>
    change Flow.entry i j (ContinuousLinearMap.id ℝ (κ → ℝ)) = _
    rw [Flow.entry_apply]
    simp [Pi.single_apply]
  | succ n =>
    rw [Series.identity,constFormalMultilinearSeries_apply_succ,_root_.zero_apply,map_zero]
    split <;> simp

theorem right {P Q : Family ℕ X ((κ → ℝ) →L[ℝ] κ → ℝ)} (s : ℕ) (x : X)
    (h : matrix P s x * matrix Q s x = 1) (n : ℕ) :
    (P ⋄ Q) s n (fun _ => x) = (Series.identity ℕ X (κ → ℝ)) s n (fun _ => x) :=
  Flow.matrix_ext fun i j => (element (P ⋄ Q) s x n i j).symm.trans
    ((congrArg (fun M : Matrix κ κ Direction => coeff n (M i j))
      ((matrix_product P Q s x).trans (h.trans (matrix_one κ s x).symm))).trans
      (element (Series.identity ℕ X (κ → ℝ)) s x n i j))

theorem head (P : Family ℕ X (Op)) (s m : ℕ) (x : X) (i j : κ) {n : ℕ} (hn : n ≤ m) :
    coeff n (capture ((P s).partialSum (m+1)) x i j) = coeff n (matrix P s x i j) := by
  rw [capture,Matrix.of_apply,element]
  exact jet_linear (Flow.entry i j) (P s) hn x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
