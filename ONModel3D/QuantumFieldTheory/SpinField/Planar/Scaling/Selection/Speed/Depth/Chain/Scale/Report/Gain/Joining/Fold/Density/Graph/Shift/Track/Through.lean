module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Matrix

/-! An equality of Taylor coefficients through one order passes through matrix multiplication and exact inversion. The input is a finite chart jet, but the formal product is computed in all degrees. -/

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

variable {n : ℕ} {A B L M : Matrix κ κ Direction}

def Through (n : ℕ) (A B : Matrix κ κ Direction) : Prop :=
  ∀ k ≤ n, ∀ i j, coeff k (A i j) = coeff k (B i j)

omit [Fintype κ] in
theorem Through.refl (n : ℕ) (A : Matrix κ κ Direction) : Through n A A :=
  fun _ _ _ _ => rfl

omit [Fintype κ] in
theorem Through.symm (h : Through n A B) : Through n B A :=
  fun k hk i j => (h k hk i j).symm

theorem Through.mul (h : Through n A B) (h' : Through n L M) : Through n (A * L) (B * M) := by
  intro k hk i j
  rw [Matrix.mul_apply,Matrix.mul_apply,map_sum,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have hh := mem_antidiagonal.mp hp
  rw [h p.1 (by omega),h' p.2 (by omega)]

theorem Through.inverse (h : Through n A B) (hA : L*A = 1) (hB : B*M = 1) :
    Through n L M := by
  have hh := ((Through.refl n L).mul h).mul (Through.refl n M)
  rw [hA,one_mul,mul_assoc L,hB,mul_one] at hh
  exact hh.symm

theorem through_series (P : Family ℕ X (Op)) (s m : ℕ) (x : X) :
    Through m (capture ((P s).partialSum (m+1)) x) (matrix P s x) :=
  fun _ hn i j => head P s m x i j hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
