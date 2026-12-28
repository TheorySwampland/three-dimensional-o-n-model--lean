module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase

/-!
# The longitudinal field in the original spin coordinates

The dose is supported in the middle annulus. The angular expectation
on the joined graph is a ratio of two ordinary free expectations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory
open NonGaussian.Residence (re_point)

variable {R : ℕ} {w : Site → ℝ} {X : Observable}

def signal (R : ℕ) (w : Site → ℝ) : Observable :=
  fun σ => ∑ x ∈ middle R, w x * (σ x).val 0

def potential (R : ℕ) (w : Site → ℝ) : Observable :=
  fun σ => Real.exp (signal R w σ)

theorem continuous_signal (R : ℕ) (w : Site → ℝ) : Continuous (signal R w) := by
  unfold signal
  fun_prop

theorem continuous_potential (R : ℕ) (w : Site → ℝ) : Continuous (potential R w) :=
  (continuous_signal R w).rexp

theorem potential_bounded (R : ℕ) (w : Site → ℝ) : IsBoundedObservable (potential R w) :=
  .of_continuous (continuous_potential R w)

theorem potential_support (R : ℕ) (w : Site → ℝ) :
    DependsOn (potential R w) (middle R : Set Site) := by
  intro σ τ h
  refine congrArg Real.exp (Finset.sum_congr rfl fun x hx => ?_)
  rw [h x hx]

theorem sample_potential (hw : ∀ x ∉ middle R, w x = 0) :
    sample (volume R) (potential R w) = field w := by
  funext z
  let σ := fillRegion (volume R) (exterior 0) ((XY.points ↥(volume R)).symm z)
  let f (x : Site) := w x * (σ x).val 0
  have he (i : ↥(volume R)) : (σ i.val).val 0 = XY.re (z i) := by
    rw [← re_point, show σ i.val = XY.point.symm (z i) from dite_eq_left i.property,
      Homeomorph.apply_symm_apply]
  change Real.exp (∑ x ∈ middle R, f x) = _
  have hs : (∑ x ∈ middle R, f x) = ∑ x ∈ volume R, f x :=
    Finset.sum_subset ((middle_subset R).trans (left_subset R))
      fun x _ hx => by simp only [f, hw x hx, zero_mul]
  rw [hs, ← Finset.sum_coe_sort (volume R)]
  exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => congrArg (w i.val * ·) (he i))

def tilted (μ : ProbabilityMeasure (SpinConfiguration 2)) (T X : Observable) : ℝ :=
  (∫ σ, X σ * T σ ∂μ.toMeasure) / ∫ σ, T σ ∂μ.toMeasure

theorem average_tilt {V : Type} [Fintype V] {W : Reading V}
    (hc : Continuous W) (hp : ∀ z, 0 < W z) (T F : Reading V) :
    Twist.average (W * T) F = Twist.average W (F * T) / Twist.average W T := by
  rw [Twist.average, Twist.average, Twist.average,
    div_div_div_cancel_right₀ (Twist.total_pos hc hp).ne']
  simp only [Pi.mul_apply, mul_assoc, mul_comm (W _)]

theorem tilted_eq_average (o : ↥(volume R)) (hw : ∀ x ∉ middle R, w x = 0)
    (hX : Continuous X) (hx : DependsOn X (volume R : Set Site)) :
    tilted (Report.freeLaw (volume R)) (potential R w) X =
      Twist.average (source o w * outside o) (sample (volume R) X) := by
  have hs := (potential_support R w).mono (Finset.coe_subset.mpr
    ((middle_subset R).trans (left_subset R)))
  have hh : DependsOn (fun σ => X σ * potential R w σ) (volume R : Set Site) :=
    fun _ _ e => congrArg₂ (· * ·) (hx e) (hs e)
  rw [weight_eq, ← sample_potential hw, average_tilt
    (W := induced betaChi o (volume R)) (Twist.continuous_graphWeight _ _ _)
    (Twist.graphWeight_pos _ _ _), tilted, Report.freeLaw,
    ← average_induced (F := fun σ => X σ * potential R w σ) betaChi o (Finset.Subset.refl _)
      (hX.mul (continuous_potential R w)) hh,
    ← average_induced betaChi o (Finset.Subset.refl _) (continuous_potential R w) hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
