module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the spin wall on which the input is priced from the intermediate empty wall and the free cube of the new ring. -/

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

def decay (ν : ProbabilityMeasure Ω) (n m : ℕ) (D θ : ℝ) :=
  ∀ X : Observable, IsBoundedObservable X → DependsOn X (box n : Set Site) →
    prediction (Mesh.Grid.centered ν X) m ≤ D*θ * prediction X n

theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ D > (0:ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 10*n ≤ m →
      ∀ θ : ℝ, Real.sqrt ((n:ℝ)/m) ≤ θ → decay ν n m D θ := by
  obtain ⟨D,hD,h⟩ :=
    Stress.Fixed.Gap.Free.Reading.Cluster.gain hν Current.bounded_twist
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp h
  refine ⟨D,hD,n₀,fun n hn m hm θ ht X hx hs => ?_⟩
  exact (hn₀ n hn m hm X hx hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hD.le) (prediction_nonneg ..))

variable [MeasurableSpace A] [MeasurableSingletonClass A]

structure Region (ν : ProbabilityMeasure Ω) (Q : Model (↥S → A))
    (R : Kernel (↥S → A) I) (T : Kernel (↥S → A) J)
    (P : Sensor A 0 L) (z : Site) (n m b : ℕ) (M D θ η : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  measured : Measured P ν Q
  forward : Forward ν M
  positive : 0 < n
  inner : n ≤ m
  outer : m ≤ b
  housed : R.Housed P z n
  remote : ∀ o, DependsOn (T.recentered P z o) (box (m-1) : Set Site)ᶜ
  residual : Residual Q T R P z b η
  contraction : decay ν n m D θ
  factor : 0 ≤ D
  lower : 0 ≤ θ
  upper : θ ≤ 1

variable (h : Region ν Q R T P z n m b M D θ η)
include h

theorem Region.housed_mid : R.Housed P z m :=
  fun g => (h.housed g).mono (coe_subset.mpr (Critical.Cut.box_subset h.inner))

theorem Region.saving (g : I → ℝ) :
    prediction (Mesh.Grid.centered ν (R.shifted P z g)) m ≤
      D*θ * (M * (R.reference P z n b).absMean g) :=
  (h.contraction _ (R.shifted_bounded P z g) (h.housed g)).trans
    (mul_le_mul_of_nonneg_left
      ((R.dominates P z h.positive (h.inner.trans h.outer) h.forward h.housed g).1)
      (mul_nonneg h.factor h.lower))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
