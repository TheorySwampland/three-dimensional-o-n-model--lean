module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Field

/-! Read the two field components on an ambient spin configuration and on a smaller free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open FixedCenter.Large.Plane (re_points im_points)

variable {Ω D S : Finset Site} {a b : Site → ℝ} {X : Observable}

def signal (Ω : Finset Site) (a b : Site → ℝ) : Observable := fun σ =>
  Real.exp (∑ i : ↥Ω, a i.val * (σ i.val).val 0) *
    Real.exp (∑ i : ↥Ω, b i.val * (σ i.val).val 1)

theorem signal_pos (Ω : Finset Site) (a b : Site → ℝ) (σ : SpinConfiguration 2) :
    0 < signal Ω a b σ := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem continuous_signal (Ω : Finset Site) (a b : Site → ℝ) :
    Continuous (signal Ω a b) := by
  unfold signal
  fun_prop

theorem signal_support (Ω : Finset Site) (hs : ∀ x ∉ S, a x = 0 ∧ b x = 0) :
    DependsOn (signal Ω a b) (S : Set Site) := by
  intro σ τ he
  refine congrArg₂ (· * ·) (congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_))
    (congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_))
  · by_cases h : i.val ∈ S
    · rw [he i.val h]
    simp only [(hs i.val h).1, zero_mul]
  · by_cases h : i.val ∈ S
    · rw [he i.val h]
    simp only [(hs i.val h).2, zero_mul]

theorem sample_signal (F : (↥Ω → Circle) → ℝ) (a b : Site → ℝ) :
    F * sample Ω (signal Ω a b) = tilt F a b := by
  funext z
  obtain ⟨σ,rfl⟩ := (XY.points ↥Ω).surjective z
  simp only [Pi.mul_apply, sample, Homeomorph.symm_apply_apply, signal, tilt,
    Dose.weight, Pressure.field, re_points, im_points, mul_assoc]
  have he (i : ↥Ω) : fillRegion Ω (exterior 0) σ i.val = σ i := dite_eq_left i.property
  simp only [he]

theorem price_average (F : (↥Ω → Circle) → ℝ) (a b : Site → ℝ) :
    price F a b = Twist.average F (sample Ω (signal Ω a b)) := by
  rw [price, ← sample_signal, Twist.average, mul_comm (F : (↥Ω → Circle) → ℝ)]
  rfl

abbrev law (D : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  volumeLaw betaChi D 0 (exterior 0)

theorem price_integral (o : ↥Ω) (hD : D ⊆ Ω)
    (hs : DependsOn (signal Ω a b) (D : Set Site)) :
    price (induced betaChi o D) a b =
      ∫ σ, signal Ω a b σ ∂(law D).toMeasure := by
  rw [price_average]
  exact average_induced betaChi o hD (continuous_signal Ω a b) hs

theorem tilted_integral (o : ↥Ω) (hD : D ⊆ Ω)
    (hs : DependsOn (signal Ω a b) (D : Set Site))
    (hX : Continuous X) (hd : DependsOn X (D : Set Site)) :
    Twist.average (tilt (induced betaChi o D) a b) (sample Ω X) =
      (∫ σ, X σ * signal Ω a b σ ∂(law D).toMeasure) /
        price (induced betaChi o D) a b := by
  have hx : DependsOn (fun σ => X σ * signal Ω a b σ) (D : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (hd he) (hs he)
  have hp : Continuous (fun σ => X σ * signal Ω a b σ) :=
    hX.mul (continuous_signal Ω a b)
  rw [← sample_signal, Pressure.average_tilt (W := induced betaChi o D) (Twist.continuous_graphWeight ..)
    (Twist.graphWeight_pos _ _ _), ← price_average]
  exact congrArg (· / price (induced betaChi o D) a b) (average_induced betaChi o hD hp hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Exterior
end
