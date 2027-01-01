module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Product

@[expose] public section
noncomputable section

/-! Make the columns finitely supported by the actual graph threshold.
No truncation is applied to the physical time-zero row. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series

variable {l : Filter ℕ} {w J : ℕ → ℝ}

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def lagCut (w J : ℕ → ℝ) (V : ℕ → Family ℕ X Y) (i : ℕ) : Family ℕ X Y :=
  fun s => if (i:ℝ) ≤ Meet.Weight.threshold w J s then V i s else 0

theorem lagCut_zero (w J : ℕ → ℝ) (V : ℕ → Family ℕ X Y) :
    lagCut w J V 0 = V 0 := by
  funext s
  exact ite_eq_left (by rw [Nat.cast_zero]; exact Real.sqrt_nonneg _)

theorem lagCut_finite (w J : ℕ → ℝ) (V : ℕ → Family ℕ X Y) (s : ℕ) :
    ∃ L, ∀ i ≥ L, lagCut w J V i s = 0 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (Meet.Weight.threshold w J s)
  exact ⟨L,fun i hi => ite_eq_right (not_le.mpr (hL.trans_le (Nat.cast_le.mpr hi)))⟩

theorem lagCut_pair (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (b k : ℕ) (V : ℕ → Family ℕ X Y) :
    ∀ᶠ s in l, ∀ i : ℕ, i ≤ depth w b s * k + 1 →
      lagCut w J V i s = V i s ∧ lagCut w J V i (s+1) = V i (s+1) := by
  filter_upwards [lag_window hw hJ hn b k] with s hs i hi
  exact ⟨ite_eq_left (hs i hi).1,ite_eq_left (hs i hi).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
