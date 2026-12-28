module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Maximum.Extremum

/-! Transfer a bound tested only on fixed laws with positive axial
reading to all homogeneous positive-axis laws. The doubling argument
then rules out invisible limits and removes every contact discrepancy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction NonGaussian
open Equator.Rigid (line)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

theorem scales_of_fixed_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0)
    (hh : ∀ P ∈ clusterLaws ν S f, 0 < line P 1 → ∃ d : ℝ, Homogeneous P d)
    (hu : ∀ P ∈ clusterLaws ν S f, 0 < line P 1 → ∀ d : ℝ, Scales P d → d < 1)
    (hQ : Q ∈ clusterLaws ν S f) :
    0 < line Q 1 ∧ ∃ Δ : ℝ, Δ < 1 ∧ Scales Q Δ := by
  have hb (P) (hP : P ∈ clusterLaws ν S f) (hp : 0 < line P 1) :
      ∃ d : ℝ, d < 1 ∧ Homogeneous P d := by
    obtain ⟨d,hd⟩ := hh P hP hp
    obtain ⟨R,hR,hr,hs⟩ := hd.fixed_at_max hν hS hf hP hp
    exact ⟨d,hu R hR (hp.trans_le hr) d hs,hd⟩
  have hp := all_visible hν hS hf hb hQ
  obtain ⟨d,hd,h⟩ := hb Q hQ hp
  exact ⟨hp,d,hd,scales_of_homogeneous hν hS hf hb hQ h (by linarith only [hd])⟩

theorem interacting_of_fixed_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist)
    (hh : ∀ P ∈ clusterLaws ν S f, HasNonGaussianMarginal P → ∃ d : ℝ, Homogeneous P d)
    (hu : ∀ P ∈ clusterLaws ν S f, HasNonGaussianMarginal P → ∀ d : ℝ, Scales P d → d < 1)
    (hQ : Q ∈ clusterLaws ν S f) :
    HasNonGaussianMarginal Q ∧ ∃ Δ : ℝ, Δ < 1 ∧ Scales Q Δ := by
  have hn (P) (hP : P ∈ clusterLaws ν S f) (hp : 0 < line P 1) :=
    (strict_of_axis hν hS hf ht hP hp).1
  obtain ⟨hp,hs⟩ := scales_of_fixed_bound hν hS hf
    (fun P hP hp => hh P hP (hn _ hP hp)) (fun P hP hp => hu P hP (hn _ hP hp)) hQ
  exact ⟨hn Q hQ hp,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
