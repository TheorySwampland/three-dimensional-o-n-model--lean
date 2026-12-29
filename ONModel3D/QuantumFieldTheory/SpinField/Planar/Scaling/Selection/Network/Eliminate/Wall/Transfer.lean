module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ K C M : ℝ}

private theorem cancel {B r : ℕ} (hB : 0 < B) (hr : 0 < r)
    {P H : ℝ} (hH : H ≤ (B : ℝ))
    (hp : ((B*r : ℕ) : ℝ)^21 * P ≤ (r:ℝ)^21 * H) :
    P ≤ ((B:ℝ)⁻¹)^20 := by
  have h₀ : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hB hr)) 21)
  refine hp.trans ((mul_le_mul_of_nonneg_left hH (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul,mul_pow,inv_pow,pow_succ (B:ℝ) 20]
  field_simp

/-- Arbitrary bounded local reads are first transported to J r, then
the one-mirror theorem controls the entire outer free wall. -/
theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    (hC : 0 ≤ C) :
    ∀ᶠ B : ℕ in atTop, ∀ {r : ℕ → ℕ} {X : ℕ → Observable},
      Tendsto r atTop atTop →
      (∀ᶠ i in atTop, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (r i) : Set Site) ∧
        prediction (X i) (r i) ≤ M) →
      ∀ [FiniteDimensional ℝ (low Q Δ 21)]
        {g : space Q Δ →L[ℝ] low Q Δ 21}, Letter.Packet.Field.Radial.System Q Δ →
        (B:ℝ)^21 * ‖g - (low Q Δ 21).orthogonalProjectionOnto‖ ≤ 1 →
        Reflected ν g r X K C →
        ∀ᶠ i in atTop, prediction (X i) (B*r i) ≤ ((B:ℝ)⁻¹)^20 := by
  obtain ⟨D,hD,hd⟩ := Construction.predictionComparison Current.bounded_twist
  obtain ⟨L,hL,hl⟩ := Shell.transfers hν Current.bounded_twist (by norm_num : (0:ℝ) ≤ 21)
  obtain ⟨J,hJ⟩ := exists_nat_gt K
  have hj : 0 < J := Nat.cast_pos.mp (hK.trans hJ)
  let U := (1+K^21)*C + 1
  have hu : 0 ≤ U := by unfold U; positivity
  let H := L*((J:ℝ)^21*(D*M)+U)

  filter_upwards [eventually_ge_atTop (2*J),tendsto_natCast_atTop_atTop.eventually_ge_atTop H]
    with B hB hB' r X hr hx inst g s hg hw
  have ht : Tendsto (fun i => J*r i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hj) hr
  have hm := uniform (J := J) s (le_refl ‖g - (low Q Δ 21).orthogonalProjectionOnto‖)
    hr hK (by linarith) hg hw
  filter_upwards [hr.eventually_gt_atTop 0,hr.eventually hd,ht.eventually hl,hx,hm]
    with i hi hd' hl' he hm'
  have hs := (hd' (X i) he.1 he.2.1 (J*r i) (Nat.le_mul_of_pos_left _ hj)).trans
    (mul_le_mul_of_nonneg_left he.2.2 (by positivity))
  have hv := hl' (B*r i) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hB)
    (X i) he.1 (dependsOn_box_mono (Nat.le_mul_of_pos_left _ hj) he.2.1)
    ((r i:ℝ)^21 * U) (by positivity) (fun j hj₁ hj₂ => by
      rw [show (21:ℝ) = ↑(21:ℕ) by norm_num,Real.rpow_natCast]
      exact hm' j hj₁ hj₂)
  rw [show (21:ℝ) = ↑(21:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast] at hv
  apply cancel (by omega) hi hB'
  refine hv.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl) hL.le).trans_eq ?_)
  unfold H
  rw [Nat.cast_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
end
