module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Finite.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Sweep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract the mean taken with the actual zeroth order law. Every coefficient then agrees with the centered spin observable used for the wall estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Filter Finset Real WordJet PowerSeries TreeJet
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open TreeJet.Scalar (slice)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site}
    {r δ η θ M K D : ℝ} {k : ℕ} {f : I → Direction}

def trim (Q : Model (↥S → A)) (R : Kernel (↥S → A) I) (f : I → Direction) :=
  fun i => f i - Q.mean R f

theorem mean_le (Q : Model (↥S → A)) (R : Kernel (↥S → A) I)
    (hf : ∀ i, testNorm k r (f i) ≤ K) :
    testNorm k r (Q.mean R f) ≤ K := by
  refine (Q.fare_mean R k r f).trans ?_
  unfold Model.fare
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (Q.charge_nonneg ..)).trans_eq
    (by rw [← sum_mul,Q.charge_total,one_mul])

theorem trim_le (Q : Model (↥S → A)) (R : Kernel (↥S → A) I)
    (hf : ∀ i, testNorm k r (f i) ≤ K) (i : I) : testNorm k r (trim Q R f i) ≤ 2*K := by
  rw [trim,two_mul]
  exact (map_sub_le_add _ _ _).trans (add_le_add (hf i) (mean_le Q R hf))

theorem slice_plain (Q : Model (↥S → A)) (T : Kernel (↥S → A) J)
    (R : Kernel (↥S → A) I) (r : ℝ) (f : I → Direction) (i : ℕ) :
    slice r (Q.plain T R f) i = Q.average T R (slice r f i) := by
  funext o
  simp only [Scalar.slice,Model.plain,Model.average,map_sum,Scalar.observe_const]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem centered (hν : IsFreeBoundaryState betaChi ν) (hq : Measured P ν Q)
    (R : Kernel (↥S → A) I) (z : Site) (r : ℝ) (f : I → Direction) (i : ℕ) :
    R.shifted P z (slice r (trim Q R f) i) =
      Mesh.Grid.centered ν (R.shifted P z (slice r f i)) := by
  have he : observe i r (Q.mean R f) =
      ∫ σ, R.shifted P z (slice r f i) σ ∂ν.toMeasure := by
    rw [← mean_eq R P hν hq z]
    simp only [Model.mean,map_sum,Scalar.observe_const,Scalar.slice]
  funext σ
  change (∑ y, R.obs P y (StatisticalMechanics.shift (-z) σ) *
      observe i r (f y - Q.mean R f)) =
    (∑ y, R.obs P y (StatisticalMechanics.shift (-z) σ) * observe i r (f y)) -
      ∫ τ, R.shifted P z (slice r f i) τ ∂ν.toMeasure
  simp only [map_sub,mul_sub,sum_sub_distrib,← sum_mul,Kernel.obs_total,one_mul,he]

theorem trim_mass (hν : IsFreeBoundaryState betaChi ν) (hq : Measured P ν Q)
    (hn : 0 < n) (hd : Forward ν M) (hh : R.Housed P z n) (k : ℕ) (r : ℝ)
    (f : I → Direction) :
    (R.reference P z n b).mass k r (trim Q R f) ≤
      (1+M) * (R.reference P z n b).mass k r f := by
  have he := (Q.fare_mean R k r f).trans (fare_reference R P hν hq z hn hd hh b f)
  rw [add_mul,one_mul]
  let D := R.reference P z n b
  refine le_trans ?_ (add_le_add le_rfl he)
  change D.mass k r (trim Q R f) ≤ D.mass k r f + testNorm k r (Q.mean R f)
  have h : D.mean (fun _ => testNorm k r (Q.mean R f)) = testNorm k r (Q.mean R f) :=
    by rw [Scalar.Charge.mean,← sum_mul,D.total,one_mul]
  rw [← h]
  unfold Scalar.Charge.mass Scalar.Charge.mean
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (map_sub_le_add _ _ _) (D.positive _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
