module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Advance.Vector
import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result

/-! Measuring the squared exterior vector on a plane event is the
original measure of that event with both mirror insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics CenterPlane NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stiffness.Markov (lower upper mirror reindex)
open Recovery.Plane (face face_le)

local notation "Config" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Config}

theorem V_density (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (h : ℕ)
    (X : Config → ℝ) (hX : IsBoundedObservable X) (hD : DependsOn X (box r : Set Site))
    (hr : r ≤ h) {A : Set Config} (hA : MeasurableSet[face] A) :
    (∫ σ in A, ‖(V ν h X hX).val σ‖^2 ∂ν.toMeasure) =
      ∫ σ in A, X (reindex (turn h) σ) * X (reindex (turn h) (reindex (mirror 0 0) σ)) ∂ν.toMeasure := by
  let F := X ∘ reindex (turn h)
  let G := F ∘ reindex (mirror 0 0)
  have hF : MemLp F 2 ν.toMeasure := turn_memLp ν h hX
  have hp := Stiffness.Markov.mirror_preserving NonGaussian.Threshold.betaChi_pos (Recovery.Plane.phase hν) 0 0
  have hG : MemLp G 2 ν.toMeasure := hF.comp_measurePreserving hp
  have hi : Integrable (G*F) ν.toMeasure := hG.integrable_mul hF
  have hFm : StronglyMeasurable[observed 2 (upper 0 0)] F :=
    (measurable_observed (hX.1.comp (turn_embedding h).measurable)
      (by simpa only [Nat.add_zero,Nat.cast_zero] using turn_depends hD hr 0)).stronglyMeasurable
  have hGm : StronglyMeasurable[observed 2 (lower 0 0)] G :=
    hFm.comp_measurable (Stiffness.Markov.measurable_reindex (e := mirror 0 0) fun y => by
      change mirror 0 0 y 0 ≤ 0 ↔ 0 ≤ y 0
      rw [Stiffness.Markov.mirror_apply]
      omega)
  have he : ν.toMeasure[G*F | face] =ᵐ[ν.toMeasure]
      fun σ => (ν.toMeasure[F | face] σ)^2 := by
    refine (Stiffness.Markov.given_mul NonGaussian.Threshold.betaChi_pos (Recovery.Plane.phase hν)
      (hG.integrable one_le_two) hGm (hF.integrable one_le_two) hFm hi).trans ?_
    filter_upwards [Stiffness.Markov.given_mirror (i := 0) (c := 0) NonGaussian.Threshold.betaChi_pos
      (Recovery.Plane.phase hν) (hF.integrable one_le_two)] with σ hσ
    change (ν.toMeasure[G | face] σ) * (ν.toMeasure[F | face] σ) = _
    rw [show ν.toMeasure[G | face] σ = ν.toMeasure[F | face] σ from hσ,pow_two]
  calc
    _ = ∫ σ in A, (ν.toMeasure[F | face] σ)^2 ∂ν.toMeasure := by
      apply integral_congr_ae
      refine ae_restrict_of_ae ?_
      filter_upwards [V_ae ν h X hX] with σ hσ
      rw [hσ]
      simp only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rfl
    _ = ∫ σ in A, ν.toMeasure[G*F | face] σ ∂ν.toMeasure :=
      integral_congr_ae (ae_restrict_of_ae he.symm)
    _ = ∫ σ in A, (G*F) σ ∂ν.toMeasure := setIntegral_condExp face_le hi hA
    _ = _ := integral_congr_ae (.of_forall fun σ => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
