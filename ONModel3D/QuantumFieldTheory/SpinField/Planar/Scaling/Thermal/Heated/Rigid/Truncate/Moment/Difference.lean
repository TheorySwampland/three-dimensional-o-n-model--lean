module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Sparse

/-! Repeated subtraction of a sparse spatial average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

variable {β H : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {X Y : Observable} {d r s m : ℕ}

def diff (d r : ℕ) : ℕ → Observable → Observable
  | 0, X => X
  | m+1, X => diff d r m X - sparse d r (diff d r m X)

theorem difference_sub (d r m : ℕ) (X Y : Observable) :
    diff d r m (X-Y) = diff d r m X - diff d r m Y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs (F G : Observable) : sparse d r (F-G) = sparse d r F - sparse d r G := by
      funext σ
      simp only [sparse_apply,Pi.sub_apply,shift_sub,Finset.sum_sub_distrib,mul_sub]
    rw [diff,ih,hs,diff,diff]
    abel

theorem shift_continuous (x : Site) (hX : Continuous X) : Continuous (shift x X) :=
  hX.comp (continuous_shift x)

theorem average_continuous (d r : ℕ) (hX : Continuous X) : Continuous (sparse d r X) := by
  have h : Continuous (fun σ => (count d)⁻¹ * ∑ i ∈ box d, shift (cell r i) X σ) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => shift_continuous (cell r i) hX)
  change Continuous (fun σ => sparse d r X σ)
  simp only [sparse_apply]
  exact h

theorem diff_continuous (d r m : ℕ) (hX : Continuous X) : Continuous (diff d r m X) := by
  induction m with
  | zero => exact hX
  | succ m ih => exact ih.sub (average_continuous d r ih)

theorem diff_abs (d r m : ℕ) (h : ∀ σ, |X σ| ≤ H) (σ) :
    |diff d r m X σ| ≤ 2^m * H := by
  induction m generalizing σ with
  | zero => simpa only [diff,pow_zero,one_mul] using h σ
  | succ m ih =>
    have hh : |sparse d r (diff d r m X) σ| ≤ 2^m * H := by
      rw [sparse_apply,abs_mul,abs_of_pos (inv_pos.mpr (count_pos d)),
        inv_mul_le_iff₀ (count_pos d),count,← nsmul_eq_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_card_nsmul _ _ _ fun _ _ => ih _)
    rw [diff,Pi.sub_apply,pow_succ',mul_assoc,two_mul]
    exact (abs_sub _ _).trans (add_le_add (ih σ) hh)

theorem diff_box (hν : Row β ν) (d r m : ℕ) (hX : InBox ν s X) :
    InBox ν (s + m * reach d r) (diff d r m X) := by
  induction m with
  | zero => simpa only [diff,zero_mul,add_zero] using hX
  | succ m ih =>
    rw [diff,Nat.succ_mul,← add_assoc]
    exact (ih.enlarge (Nat.le_add_right ..)).sub (Detect.Displacement.average_support hν ih
      (fun _ hu => cell_inside r hu))

theorem box_of_continuous (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site)) : InBox ν r X :=
  ⟨hX.measurable,hX.memLp_of_hasCompactSupport (.of_compactSpace _),hd⟩

theorem shift_sparse (x : Site) (d r : ℕ) (X : Observable) :
    shift x (sparse d r X) = sparse d r (shift x X) := by
  have he (y : Site) : shift x (shift y X) = shift y (shift x X) := by
    rw [shift_shift,shift_shift,add_comm]
  funext σ
  change sparse d r X (QFTInfra.LatticeMaximalCorrelation.translate x σ) = _
  simp only [sparse_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_)
  exact congrFun (he _) _

theorem rest_step (d r m : ℕ) (X : Observable) :
    X - diff d r (m+1) X =
      sparse d r X + ((X - diff d r m X) - sparse d r (X - diff d r m X)) := by
  have he (Y : Observable) : sparse d r (X-Y) = sparse d r X - sparse d r Y := by
    funext σ
    simp only [sparse_apply,Pi.sub_apply,shift_sub,Finset.sum_sub_distrib,mul_sub]
  rw [diff,he]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
end
