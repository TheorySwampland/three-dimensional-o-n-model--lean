module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Monotone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Axis

/-!
# Rescaling the pin covariance on a fixed axis

Changing the observation scale leaves the pin radius unchanged.
A floor is taken for each new observation scale, and a second floor
places the target displacement on the original axis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

namespace Newton

open StatisticalMechanics

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {C : ℝ → ℝ} {r t : ℝ}

/-- Along each sequence of integer displacements approaching a fixed
positive radius the limit is read off from the radial covariance. -/
def AxisLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ → ℕ)
    (C : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ i : ℕ → ℕ,
    Tendsto (fun n => (i n : ℝ) / (q n : ℝ)) atTop (𝓝 r) →
      Tendsto (fun n => (q n : ℝ) * D ν (s n) (Pi.single 0 (i n : ℤ))) atTop (𝓝 (C r))

theorem axis_of_displacement
    (hd : ∀ i : ℕ → Site, ∀ z : Point 2, z ≠ 0 →
      Tendsto (fun n => Law.point (q n) (i n)) atTop (𝓝 z) →
      Tendsto (fun n => (q n : ℝ) * D ν (s n) (i n)) atTop (𝓝 (C (Interaction.radius z)))) :
    AxisLimit ν s q C := by
  intro t ht i hi
  let z : Point 2 := Pi.single 0 t
  have hz : z ≠ 0 := Pi.single_ne_zero_iff.mpr ht.ne'
  have he : Interaction.radius z = t := by
    simp [Interaction.radius, z, Pi.single_apply, Real.sqrt_sq ht.le]
  have hl : Tendsto (fun n => Law.point (q n) (Pi.single 0 (i n : ℤ))) atTop (𝓝 z) := by
    refine tendsto_pi_nhds.mpr ?_
    intro j
    by_cases hj : j = 0
    · subst j
      simpa only [Law.point, Pi.single_eq_same, Int.cast_natCast, z] using! hi
    · simp only [Law.point, z, Pi.single_eq_of_ne hj, Int.cast_zero, zero_div]
      exact tendsto_const_nhds
  simpa only [he] using hd _ z hz hl

/-- The observation scale shrinks by a fixed factor in one row. -/
def shrink (t : ℝ) (n : ℕ) : ℕ := ⌊t * n⌋₊

theorem shrink_grows (hq : Tendsto q atTop atTop) (ht : 0 < t) :
    Tendsto (fun n => shrink t (q n)) atTop atTop :=
  (tendsto_nat_floor_mul_atTop t ht).comp hq

theorem shrink_ratio (hq : Tendsto q atTop atTop) (ht : 0 < t) :
    Tendsto (fun n => (shrink t (q n) : ℝ) / q n) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp hq)

/-- A fixed physical radius at the new observation scale. -/
def scaled (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (r : ℝ) : ℝ :=
  r * ((q : ℝ) * D ν s (Pi.single 0 (shrink r q : ℤ)))

theorem AxisLimit.scaled_limit (h : AxisLimit ν s q C)
    (hq : Tendsto q atTop atTop) (hr : 0 < r) :
    Tendsto (fun n => scaled ν (s n) (q n) r) atTop (𝓝 (weighted C r)) :=
  (h r hr _ (shrink_ratio hq hr)).const_mul r

theorem AxisLimit.scaled_row (h : AxisLimit ν s q C)
    (hq : Tendsto q atTop atTop) (hr : 0 < r) (ht : 0 < t) :
    Tendsto (fun n => scaled ν (s n) (shrink t (q n)) r) atTop (𝓝 (weighted C (r*t))) := by
  let u n := shrink t (q n)
  have hu : Tendsto u atTop atTop := shrink_grows hq ht
  have hr' : Tendsto (fun n => (shrink r (u n) : ℝ) / q n) atTop (𝓝 (r*t)) := by
    refine ((shrink_ratio hu hr).mul (shrink_ratio hq ht)).congr' ?_
    filter_upwards [hu.eventually_gt_atTop 0] with n hn
    change (shrink r (u n) : ℝ) / u n * ((u n : ℝ) / q n) = _
    rw [div_mul_div_cancel₀ (Nat.cast_pos.mpr hn).ne']
  refine (((shrink_ratio hq ht).const_mul r).mul (h _ (mul_pos hr ht) _ hr')).congr' ?_
  filter_upwards [hq.eventually_gt_atTop 0] with n hn
  change r * ((u n : ℝ) / q n) * (q n * D ν (s n) (Pi.single 0 (shrink r (u n) : ℤ))) =
    r * ((u n : ℝ) * _)
  field_simp
  rfl

theorem scaled_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) :
    scaled ν s q 1 = q * D ν s (Pi.single 0 (q : ℤ)) := by
  simp [scaled, shrink]

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
