module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Opposite

/-! Evaluate the Gibbs change on a configuration mirrored across
the time plane. Both sides then have the same positive square root,
which determines the multiplier on the original upper half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Function Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Equator.Plane.Bridge (sideFactor_pair sideFactor_pos sideFactor_depends)
open Thermal.Exclusion.Detection.Positive (cube amplitude energy_pos amplitude_positive)

private theorem reflect_twice (v : Site) : mirror 0 0 (mirror 0 0 v) = v := by
  simpa only [Stiffness.Markov.mirror_symm] using (mirror 0 0).symm_apply_apply v

private theorem doubled (σ : SpinConfiguration 2) :
    ∃ τ : SpinConfiguration 2, reindex (mirror 0 0) τ = τ ∧
      ∀ v ∈ Stiffness.Markov.upper 0 0, τ v = σ v := by
  let τ : SpinConfiguration 2 := fun v => if 0 ≤ v 0 then σ v else σ (mirror 0 0 v)
  refine ⟨τ,?_,fun v hv => ite_eq_left (show 0 ≤ v 0 from hv)⟩
  funext v
  change τ (mirror 0 0 v) = τ v
  by_cases hz : v 0 = 0
  · rw [Stiffness.Markov.mirror_level (show v ∈ level 0 0 from hz)]
  simp only [τ,Stiffness.Markov.mirror_apply,reflect_twice]
  split_ifs <;> first | rfl | omega

private theorem bottom_depends (h : ℕ) :
    DependsOn (fun σ => bottom h (oriented σ)) (Stiffness.Markov.upper 0 0) := by
  intro σ τ he
  have hf : Positive.fold (cube h) (Positive.project h (oriented σ)) =
      Positive.fold (cube h) (Positive.project h (oriented τ)) := by
    refine Positive.Opposite.folds fun u hu => he (exchange u.val) ?_
    change 0 ≤ u.val (axis 0)
    simpa [axis] using hu
  change amplitude (cube h) (Positive.energy h) (Positive.project h (oriented σ)) =
    amplitude (cube h) (Positive.energy h) (Positive.project h (oriented τ))
  rw [amplitude,amplitude,hf]

private theorem bottom_sq {σ : SpinConfiguration 2} (he : reindex (mirror 0 0) σ = σ) :
    bottom h (oriented σ) ^ 2 = Positive.energy h (Positive.project h (oriented σ)) := by
  have hs := Positive.Opposite.split_energy (h := h) (Positive.project h (oriented σ))
  have ht : Positive.project h (oriented σ) ∘ (cube h).flip =
      Positive.project h (oriented (reindex (mirror 0 0) σ)) := by rw [oriented_mirror]; rfl
  rw [ht,he] at hs
  rw [sq]
  exact hs

theorem bottom_pos (h : ℕ) (σ : SpinConfiguration 2) : 0 < bottom h σ :=
  amplitude_positive _ (energy_pos h) _

theorem change_root (hh : 1 ≤ h) (hs : Within h s) (B : Gate x y) (σ : SpinConfiguration 2) :
    bottom h (oriented (B.change σ)) =
      B.factor (reindex (mirror 0 0) σ) * bottom h (oriented σ) := by
  obtain ⟨τ,ht,he⟩ := doubled σ
  have he' : ∀ v ∈ Stiffness.Markov.upper 0 0, B.change τ v = B.change σ v := by
    intro v hv
    simp only [Gate.change,CenterPlane.turn,he v hv]
  have hf : B.factor τ = B.factor (reindex (mirror 0 0) σ) := by
    rw [← ht]
    refine sideFactor_depends s B.rot fun v hv => he (mirror 0 0 v) ?_
    change 0 ≤ mirror 0 0 v 0
    change v 0 ≤ 0 at hv
    rw [Stiffness.Markov.mirror_apply]
    omega
  have hb : bottom h (oriented τ) = bottom h (oriented σ) := bottom_depends h he
  have hb' : bottom h (oriented (B.change τ)) = bottom h (oriented (B.change σ)) :=
    bottom_depends h he'
  rw [← hb',← hb,← hf]
  have hc : reindex (mirror 0 0) (B.change τ) = B.change τ := by
    have hi := B.reflect_change τ
    change _ = B.change (reindex (mirror 0 0) τ) at hi
    rwa [ht] at hi
  have hδ : B.factor τ ^ 2 = CenterPlane.changeWeight betaChi (area s) B.rot τ := by
    rw [sq,← sideFactor_pair]
    change _ = B.factor (reindex (mirror 0 0) τ) * B.factor τ
    rw [ht]
  have hp : 0 ≤ B.factor τ := (sideFactor_pos ..).le
  refine (sq_eq_sq₀ (bottom_pos _ _).le (mul_nonneg hp (bottom_pos _ _).le)).mp ?_
  rw [bottom_sq hc,energy_change hh hs,mul_pow,hδ,bottom_sq ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
