module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support

/-! A midpoint bound on the actual uncentered reading. The two
endpoint mirrors can be strictly closer than the exact arithmetic
midpoint requires, which will absorb rounding to lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical MeasureTheory NonGaussian Stress.Fixed
open Shell.Slide (Local lower upper pair)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {r a b m : ℕ}

private theorem left (hF : IsBoundedObservable F) (h : DependsOn F (box r : Set Site))
    (ha : r ≤ a) : Local (lower 1 a) F :=
  ⟨hF,_,(box r).finite_toSet,fun _ hx =>
    (Construction.Displacement.coord_le hx 1).2.trans (Nat.cast_le.mpr ha),h⟩

theorem reflection_sq (hν : IsFreeBoundaryState betaChi ν) (hF : IsBoundedObservable F)
    (h : DependsOn F (box r : Set Site)) (ha : r ≤ a) :
    reflection ν F a ^ 2 = pair ν 1 a F F := by
  obtain ⟨S,hS,hsl,hx⟩ := (left hF h ha).restrict ν
  have hp : 0 ≤ pair ν 1 a F F := Dipole.Reflection.scalar_nonneg
    (NonGaussian.Threshold.reflected hν).1 (Normal.axis 1) (k := 2*a)
      hS (.inl (fun _ hy => mul_le_mul_of_nonneg_left (hsl hy) (by norm_num : (0:ℤ) ≤ 2))) hx
  change Real.sqrt (∫ σ, F σ * F (σ ∘ axisReflection 1 (2*a)) ∂ν.toMeasure) ^ 2 = _
  rw [← Normal.axis_mirror]
  exact Real.sq_sqrt hp

theorem midpoint (hν : IsFreeBoundaryState betaChi ν) (hF : IsBoundedObservable F)
    (h : DependsOn F (box r : Set Site))
    (ha : r ≤ a) (hb : r ≤ b) (hm : a+b ≤ 2*m) :
    reflection ν F m ^ 2 ≤ reflection ν F a * reflection ν F b := by
  have hl := left hF h ha
  have hu : Local (upper 1 (2*m-(b:ℤ))) (Shell.Slide.flip 1 m F) := by
    apply (left hF h hb).pull ((Normal.axis 1).mirror (2*m))
    intro x hx
    change x 1 ≤ (b:ℤ) at hx
    change 2*(m:ℤ)-b ≤ (Normal.axis 1).mirror (2*m) x 1
    rw [Normal.axis_mirror,axisReflection,Function.update_self]
    omega
  have hr := (NonGaussian.Threshold.reflected hν).1
  have hi := Shell.Slide.pair_sq_le hr (by omega) hl hu
  rw [Shell.Slide.pair_flip hr hF,sub_sub_cancel] at hi
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,reflection_sq hν hF h ha,reflection_sq hν hF h hb,
    reflection_sq hν hF h (show r ≤ m by omega)]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
