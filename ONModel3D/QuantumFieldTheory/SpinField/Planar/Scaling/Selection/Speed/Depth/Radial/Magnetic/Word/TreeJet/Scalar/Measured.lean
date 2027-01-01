module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The real constant coefficient is measured on the same spins as the local free-box price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier (reader)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {L m n b : ℕ}
    {S : Finset Site} {D E : Set Site} {ν : ProbabilityMeasure Ω}
    (Y : Kernel (↥S → A) I) (P : Sensor A 0 L)
    {r δ η M K : ℝ} {k : ℕ}

open Reference
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : Model (↥S → A)}

def Measured (P : Sensor A 0 L) (ν : ProbabilityMeasure Ω) (Q : Model (↥S → A)) :=
  ∀ y, Q.base y = entries ((reader P).draw ν) S y

theorem mean_eq (hν : IsFreeBoundaryState betaChi ν) (h : Measured P ν Q)
    (z : Site) (f : I → ℝ) :
    ∑ i, Q.charge Y i * f i = ∫ σ, Y.shifted P z f σ ∂ν.toMeasure := by
  rw [Kernel.shifted]
  simp only [Function.comp_apply]
  rw [Kernel.value_shift Y P hν (-z)]
  unfold Measured at h
  simp only [Model.charge,Model.mass,h,Meet.Mixing.mean,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem compare_reading (hν : IsFreeBoundaryState betaChi ν) (h : Measured P ν Q)
    (z : Site) (hm : 0 < m) (hd : Forward ν M) (hu : Y.Housed P z m)
    (b : ℕ) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, Q.charge Y i * f i ≤ M * (Y.reference P z m b).mean f := by
  rw [mean_eq Y P hν h z,Kernel.reference_mean]
  have hh := (hd.2 m hm _ (Y.shifted_bounded P z f) (hu f)).1
  simp only [abs_of_nonneg (Y.shifted_nonneg P z hf _)] at hh
  exact hh

theorem fare_reference (hν : IsFreeBoundaryState betaChi ν) (h : Measured P ν Q)
    (z : Site) (hm : 0 < m) (hd : Forward ν M) (hu : Y.Housed P z m)
    (b : ℕ) (f : I → Direction) :
    Q.fare Y k r f ≤ M * (Y.reference P z m b).mass k r f :=
  compare_reading Y P hν h z hm hd hu b _ fun _ => apply_nonneg ..

theorem compare_join (hν : IsFreeBoundaryState betaChi ν) (h : Measured P ν Q)
    (z : Site) (hm : 0 < m) (hd : Forward ν M) (hu : Y.Housed P z m)
    (b : ℕ) (W : Kernel (↥S → A) J) (a : J → Direction) (f : I → Direction)
    (ha : ∀ i, testNorm k r (a i) ≤ K) :
    Q.fare (W.join Y) k r (fun x => a x.1*f x.2) ≤
      K * (M * (Y.reference P z m b).mass k r f) := by
  have hk : 0 ≤ K := by
    by_contra! hn
    have hz : ∑ j, Q.charge W j = 0 := sum_eq_zero fun j _ =>
      (hn.not_ge ((apply_nonneg ..).trans (ha j))).elim
    exact one_ne_zero ((Q.charge_total W).symm.trans hz)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fare_reference Y P hν h z hm hd hu b f) hk)
  rw [Model.fare,Fintype.sum_prod_type,sum_comm,Model.fare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Q.right W Y i,sum_mul,mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact (mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right (ha j) (apply_nonneg ..))) (Q.charge_nonneg ..)).trans_eq
    (mul_left_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
