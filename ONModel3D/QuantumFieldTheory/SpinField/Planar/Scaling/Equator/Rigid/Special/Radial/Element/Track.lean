module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Mark
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift

/-! Reflected and translated lattice sites track the two Euclidean words
even when the test points move with the lattice mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open StatisticalMechanics.Stiffness.Markov (mirror)
open Planar.Stress (position)
open Axis.Purity.Insert (Grid lift)
open Collision (rounded)
open scoped Topology

variable {m n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)

private theorem mirror_position (a : Spacing) (u : Site) :
    position a (mirror 0 0 u) = reverseTime 2 (position a u) := by
  funext j
  change a.val * ((Function.update u 0 (2*0-u 0) j : ℤ) : ℝ) = _
  by_cases hj : j = 0 <;> simp [hj, reverseTime, position]

private theorem sum_position (a : Spacing) (u v : Site) :
    position a (u + v) = position a u + position a v := by
  funext j
  simp only [position, Pi.add_apply, Int.cast_add, mul_add]

theorem continuous_reverseTime : Continuous (reverseTime 2) := by
  unfold reverseTime
  exact continuous_pi fun j => by
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      exact (continuous_apply _).neg
    · simp only [ite_eq_right hj]
      exact continuous_apply _

theorem sites_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (z : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {y : ℕ → Config 2 (m+n)} {x : Config 2 (m+n)}
    (hy : ∀ j, Tendsto (fun i => rounded (g.a (φ i)) (y i j)) atTop (𝓝 (x j))) :
    ∀ j, Tendsto (fun i => position (g.a (φ i)) (sites (g.a (φ i)) (edges m n t z a b (φ i)) (y i) j))
      atTop (𝓝 (marks m n z a b x j)) := by
  have hz : Tendsto (fun i => position (g.a (φ i)) (step t (-z) (φ i))) atTop (𝓝 (planePoint (-z))) :=
    (Axis.MagneticNet.offset_limit g.speed g.scale (-z)).comp hφ
  intro j
  cases j using Fin.addCases with
  | left j =>
    simp only [sites, edges, Fin.append_left, leftSite, marks, mirror_position, sum_position]
    exact (continuous_reverseTime.tendsto _).comp (hz.add (hy _))
  | right j =>
    have hl (i j : ℕ) : lift (i+j) = lift i + lift j := by
      simp only [lift, Nat.cast_add, Pi.single_add]
    simp only [sites, edges, Fin.append_right, rightSite, marks, hl, sum_position]
    exact (((g.track_time ha).comp hφ).add ((g.track_time hb).comp hφ)).add (hz.add (hy _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
