module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Smooth.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Energy

/-! # Upper bound on the quadratic error in an enlarged board -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Recovery.Smooth (board board_card potential cost)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : Spacing}
    {U W : Set (Point 2)} {K : ℕ} {C ε r A : ℝ}

theorem Cover.energy {ι : Type} [Fintype ι] (T : Cover U W K ι r)
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : a.val ≤ r/4) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ A * Critical.amplitude ν (meshRadius (fine K a)))
    (hr : ∀ x x' : Site, dist (location a x) (location a x') ≤ 4*r →
      ∑ y ∈ board (fine K a), |twoPoint ν (y-x') - twoPoint ν (y-x)| ≤ ε * boxSum ν (meshRadius (fine K a)))
    {V : Finset Site} {w : Site → ℝ} {b : ι → ℝ}
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' U) (hw : ∀ x ∈ V, |w x| ≤ C)
    (hb : ∀ y, |T.expand a (T.coefficient a V w) y - T.expand a b y| ≤ ε) :
    spinForm ν (board (fine K a)) (fun x => t * T.difference a V w b x) ≤ cost A C * ε := by
  let H := 1000001*C+1
  let X := boxSum ν (meshRadius (fine K a))
  have hH : 0 < H := by unfold H; positivity
  have hX : 0 < X := Threshold.boxSum_pos hν _
  have hK := slidingConstant_pos
  have hd := T.difference_bound ha hC hV hw (fun y => (hb y).trans hε')
  have he := T.dual_bound ha hC (show 0 ≤ H * (ε * X) by positivity) hV hw hε hb
    (potential ν (fine K a) (T.difference a V w b)) (Recovery.Smooth.potential_bound hν hd)
    (fun x y hxy => Recovery.Smooth.potential_change hd x y (hr x y hxy))
  rw [Recovery.Smooth.form_eq]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (sq_nonneg _)).trans ?_
  have hc : 0 ≤ C * (H * (ε * X)) + ε * (H * (144 * slidingConstant * X)) :=
    by positivity
  refine (mul_le_mul (pow_le_pow_left₀ ht hu 2)
    (mul_le_mul_of_nonneg_right (board_card (fine K a)) hc)
    (mul_nonneg (Nat.cast_nonneg _) hc) (sq_nonneg _)).trans_eq ?_
  have hbase : Critical.amplitude ν (meshRadius (fine K a)) ^ 2 * ((meshRadius (fine K a):ℝ)^3 * X) = 1 :=
    amplitude_sq_mul (Mesh.input_of_free hν).positive.twoPoint_nonneg (meshRadius_pos (fine K a))
  calc
    _ = cost A C * ε * (Critical.amplitude ν (meshRadius (fine K a)) ^ 2 *
        ((meshRadius (fine K a):ℝ)^3 * X)) := by
          unfold cost H
          ring
    _ = _ := by rw [hbase,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth
end
