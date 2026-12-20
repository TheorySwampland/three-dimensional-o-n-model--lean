module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PointDecay
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Sliding
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap

/-! The two distance powers of the off-diagonal lattice covariance
in arbitrary mesh units, as in the last section of os/envelope.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState exists_dist_eq_coord)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {l n : ℕ} {z : Site} {r : ℝ}

theorem amplitude_sq_susceptibility (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) :
    amplitude ν n ^ 2 * susceptibility ν n = (n:ℝ)⁻¹ ^ 3 := by
  rw [inv_pow,← one_div,eq_div_iff (by positivity),mul_assoc,
    mul_comm (susceptibility ν n),amplitude_sq_mul hg hn]

theorem near_spinTwoPoint (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hl : 0 < l) (hz : (l:ℝ) ≤ dist z 0) (hln : l ≤ n) :
    amplitude ν n ^ 2 * spinTwoPoint ν z ≤
      pointDecayConstant * (n:ℝ)⁻¹ ^ 3 * (l:ℝ)⁻¹ ^ 3 := by
  refine (mul_le_mul_of_nonneg_left (spinTwoPoint_decay hr hs hg hl hz)
    (sq_nonneg (amplitude ν n))).trans ?_
  have hC := pointDecayConstant_pos
  calc
    _ ≤ amplitude ν n ^ 2 * (pointDecayConstant * susceptibility ν n / (l:ℝ)^3) := by
      have := susceptibility_mono hg hln
      gcongr
    _ = _ := by
      rw [← amplitude_sq_susceptibility hg (hl.trans_le hln),inv_pow,div_eq_mul_inv]
      ring

theorem far_spinTwoPoint (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hn : 0 < n) (hz : (l:ℝ) ≤ dist z 0) (hnl : n ≤ l) :
    amplitude ν n ^ 2 * spinTwoPoint ν z ≤
      pointDecayConstant * slidingConstant * (n:ℝ)⁻¹ ^ 5 * (l:ℝ)⁻¹ := by
  have hl := hn.trans_le hnl
  refine (mul_le_mul_of_nonneg_left (spinTwoPoint_decay hr hs hg hl hz)
    (sq_nonneg (amplitude ν n))).trans ?_
  have hC := pointDecayConstant_pos
  calc
    _ = pointDecayConstant * amplitude ν n ^ 2 * (l:ℝ)⁻¹ *
        (susceptibility ν l / (l:ℝ)^2) := by ring
    _ ≤ pointDecayConstant * amplitude ν n ^ 2 * (l:ℝ)⁻¹ *
        (slidingConstant * (susceptibility ν n / (n:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (sliding_of_reflection hr hs hg hn hnl) (by positivity)
    _ = pointDecayConstant * slidingConstant *
        (amplitude ν n ^ 2 * susceptibility ν n) * (n:ℝ)⁻¹ ^ 2 * (l:ℝ)⁻¹ := by ring
    _ = _ := by rw [amplitude_sq_susceptibility hg hn]; ring

def gridDecayConstant : ℝ := pointDecayConstant * (8 + 32 * slidingConstant)

theorem gridDecayConstant_pos : 0 < gridDecayConstant := by
  have := slidingConstant_pos
  unfold gridDecayConstant
  exact mul_pos pointDecayConstant_pos (by positivity)

/-- The two cell volumes are explicit. No relation between the mesh
and reciprocal integers is required. -/
theorem grid_spinTwoPoint (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (b : Spacing) (x y : Site) (hr' : 0 < r)
    (hxy : r ≤ dist (latticePoint b.val x) (latticePoint b.val y)) :
    amplitude ν (meshRadius b) ^ 2 * spinTwoPoint ν (y-x) ≤
      gridDecayConstant * (r⁻¹ ^ 3 + r⁻¹) * b.val^6 := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord y x
  let l := (y i - x i).natAbs
  have he : dist y x = (l:ℝ) := by
    rw [hi,← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have hz : (l:ℝ) ≤ dist (y-x) 0 := by rw [dist_sub_eq_dist_add_left,zero_add,he]
  rw [dist_sample_site,dist_comm,he] at hxy
  have hb : 0 < b.val := b.property
  have hl : 0 < (l:ℝ) := pos_of_mul_pos_right (hr'.trans_le hxy) hb.le
  have hli : (l:ℝ)⁻¹ ≤ b.val * r⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hl,mul_right_comm,← div_eq_mul_inv,one_le_div hr']
    exact hxy
  have hn := inv_meshRadius_le b
  have hC := pointDecayConstant_pos
  have hS := slidingConstant_pos
  rcases le_total l (meshRadius b) with h | h
  · refine (near_spinTwoPoint hr hs hg (Nat.cast_pos.mp hl) hz h).trans ?_
    calc
      _ ≤ pointDecayConstant * (2*b.val)^3 * (b.val*r⁻¹)^3 := by gcongr
      _ = pointDecayConstant * 8 * r⁻¹ ^ 3 * b.val^6 := by ring
      _ ≤ _ := by
        have hle : pointDecayConstant * 8 ≤ gridDecayConstant := by
          unfold gridDecayConstant
          gcongr
          exact le_add_of_nonneg_right (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hle (le_add_of_nonneg_right (by positivity))
            (by positivity) gridDecayConstant_pos.le) (by positivity)
  · refine (far_spinTwoPoint hr hs hg (meshRadius_pos b) hz h).trans ?_
    calc
      _ ≤ pointDecayConstant * slidingConstant * (2*b.val)^5 * (b.val*r⁻¹) := by gcongr
      _ = pointDecayConstant * (32*slidingConstant) * r⁻¹ * b.val^6 := by ring
      _ ≤ _ := by
        have hle : pointDecayConstant * (32*slidingConstant) ≤ gridDecayConstant := by
          unfold gridDecayConstant
          gcongr
          exact le_add_of_nonneg_left (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hle (le_add_of_nonneg_left (by positivity))
            (by positivity) gridDecayConstant_pos.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
