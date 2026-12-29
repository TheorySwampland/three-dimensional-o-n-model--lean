module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote.Limit
import Mathlib.Tactic.Linarith

/-! Far-away true angles contribute arbitrarily little to the
conditional prediction of a bounded local spin observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote

open Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Gap.Report (Test)
open Scaling.Equator.Arm.Opening.Guard (Flat)
open Scaling.Equator.Arm.Opening.Guard.Corner (cube_le)
open Stress.Fixed.Construction.Displacement
open Cell (information)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The same truncation works for any finite retained planar record and
any distant set, including the whole distant portion of the plane. -/
theorem eventually_prediction (hν : IsFreeBoundaryState betaChi ν)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N ≤ M ∧ ∀ᶠ r : ℕ in atTop, ∀ (o : Site) (J P : Finset Site) (Q : Set Site),
      Flat J → P ⊆ move o (box (N*r)) → Disjoint Q (move o (box (M*r)) : Set Site) →
      ∀ F : Ω → ℝ, Test F 1 → DependsOn F (P : Set Site) →
        (∫ σ, (ν.toMeasure[F | information ((J : Set Site) ∪ Q)] σ -
          ν.toMeasure[F | information (J : Set Site)] σ)^2 ∂ν.toMeasure) ≤ ε := by
  obtain ⟨M,hM,hC⟩ := eventually_cmi hν hN (half_pos hε)
  refine ⟨M,hM,?_⟩
  filter_upwards [hC] with r hr o J P Q hJ hP hQ F hF hdep
  apply infinite_of_finite hF
  intro A hA
  have hAF : Disjoint A (move o (box (M*r))) :=
    Finset.disjoint_left.mpr fun _ hi hu => Set.disjoint_left.mp hQ (hA hi) hu
  have hPin : P ⊆ move o (box (M*r)) :=
    hP.trans (cube_le (Nat.mul_le_mul_right _ hM))
  refine (finite_gap hν (hAF.mono_right hPin).symm hF hdep).trans ?_
  linarith only [hr o J P A hJ hP hAF]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Remote
end
