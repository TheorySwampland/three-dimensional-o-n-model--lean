module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! The mirror bound returns to the prediction on a larger free wall.
Any power below the band may be kept, by enlarging the fixed ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ K C D M q b : ℝ}

private theorem cancel {B r : ℕ} (hB : 0 < B) (hr : 0 < r)
    {P H : ℝ} (hH : H ≤ (B : ℝ)^(q-b))
    (hp : ((B*r : ℕ) : ℝ)^q * P ≤ (r:ℝ)^q * H) :
    P ≤ (B:ℝ)^(-b) := by
  have h₀ : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have h₁ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [Nat.cast_mul,Real.mul_rpow h₀.le h₁.le,mul_right_comm,mul_comm _ ((r:ℝ)^q)] at hp
  have h₂ := (le_of_mul_le_mul_left hp (Real.rpow_pos_of_pos h₁ q)).trans hH
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos h₀ q)
  rwa [← Real.rpow_add h₀,← sub_eq_add_neg]

/-- The ratio is fixed before the exterior row, the mesh and the input. -/
theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K) (hq : 0 ≤ q)
    (hb : b < q) (hC : 0 ≤ C) (hD : 0 ≤ D) (M : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ {r : ℕ → ℕ} {X : ℕ → Observable},
      Tendsto r atTop atTop →
      (∀ᶠ i in atTop, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (r i) : Set Site) ∧
        prediction (X i) (r i) ≤ M) →
      ∀ [FiniteDimensional ℝ (low Q Δ q)]
        {g : space Q Δ →L[ℝ] low Q Δ q}, Letter.Packet.Field.Radial.System Q Δ →
        (B:ℝ)^q * ‖g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 →
        Reflected ν g r X K C D →
        ∀ᶠ i in atTop, prediction (X i) (B*r i) ≤ (B:ℝ)^(-b) := by
  obtain ⟨E,hE,hd⟩ := Construction.predictionComparison Current.bounded_twist
  obtain ⟨L,hL,hl⟩ := Shell.transfers hν Current.bounded_twist hq
  obtain ⟨J,hJ⟩ := exists_nat_gt K
  have hj : 0 < J := Nat.cast_pos.mp (hK.trans hJ)
  let U := (1+K^q)*C + K^q*D + 1
  have hu : 0 ≤ U := by unfold U; positivity
  let H := L*((J:ℝ)^q*(E*M)+U)
  have ht₀ : Tendsto (fun B : ℕ => (B:ℝ)^(q-b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop

  filter_upwards [eventually_ge_atTop (2*J),ht₀.eventually_ge_atTop H]
    with B hB hB' r X hr hx inst g s hg hw
  have ht : Tendsto (fun i => J*r i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hj) hr
  have hm := uniform (J := J) s hq (le_refl ‖g - (low Q Δ q).orthogonalProjectionOnto‖)
    hr hK (by linarith) hg hw
  filter_upwards [hr.eventually_gt_atTop 0,hr.eventually hd,ht.eventually hl,hx,hm]
    with i hi hd' hl' he hm'
  have hs := (hd' (X i) he.1 he.2.1 (J*r i) (Nat.le_mul_of_pos_left _ hj)).trans
    (mul_le_mul_of_nonneg_left he.2.2 (by positivity))
  have hv := hl' (B*r i) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hB)
    (X i) he.1 (dependsOn_box_mono (Nat.le_mul_of_pos_left _ hj) he.2.1)
    ((r i:ℝ)^q * U) (by positivity) hm'
  apply cancel (by omega) hi hB'
  refine hv.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl) hL.le).trans_eq ?_)
  unfold H
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
