module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe

/-! Uniform separation from the Newton exponent on the compact
fixed set. The contact branch already has exponent three halves.
Every other fixed law interacts under the lattice twist estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical Critical.Interaction NonGaussian
open Equator.Orbit (timeAct fixed_iff_scales)
open Equator (fixed)
open Equator.Law (dimension_extrema scales_iff dimension_eq)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem dimension_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f)
    (hs : Scales Q Δ) : 1/2 < Δ := by
  by_cases he : Δ = 3/2
  · norm_num [he]
  exact dimension hν hS hf hQ (strict_of_scales hν hS hf ht hQ hs he).1 hs

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) :
    ∃ ε > (0:ℝ), ∀ Q ∈ clusterLaws ν S f, ∀ Δ : ℝ, Scales Q Δ → 1/2 + ε ≤ Δ := by
  let F := fixed (clusterLaws ν S f) (timeAct f)
  have hm (Q) (hQ : Q ∈ clusterLaws ν S f) (Δ) (hs : Scales Q Δ) : Q ∈ F :=
    ⟨hQ,(fixed_iff_scales hν hS hf hQ).mpr ⟨Δ,hs⟩⟩
  by_cases hn : F.Nonempty
  · obtain ⟨P,hP,_,_,he⟩ := dimension_extrema hν hS hf hn
    have hp := dimension_of_twist hν hS hf ht hP.1 ((scales_iff hν hS hf hP).mpr rfl)
    refine ⟨Equator.Law.dimension f P - 1/2,sub_pos.mpr hp,fun Q hQ Δ hs => ?_⟩
    rw [← dimension_eq hν hS hf hQ hs,add_comm,sub_add_cancel]
    exact (he Q (hm Q hQ Δ hs)).1
  exact ⟨1,one_pos,fun Q hQ Δ hs => (hn ⟨Q,hm Q hQ Δ hs⟩).elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
