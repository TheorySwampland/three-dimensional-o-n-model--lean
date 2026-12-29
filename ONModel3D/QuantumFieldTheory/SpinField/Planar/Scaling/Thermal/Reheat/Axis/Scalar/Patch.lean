module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Result
import Mathlib.Tactic.Linarith

/-! The magnetic pulses already used to detect a supporting power
also identify all magnetic words when that power is exact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation
open Equator.Rigid (line)
open UniqueCFT.Modular.Inclusion
open Infrared (cluster)

variable {P : FieldLaw 2} {G : ℝ → ℝ} {S : LatticeFamily} {η c C D : ℝ}
    {V : cluster P G → Type*} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [∀ x, CompleteSpace (V x)]
    {H : ∀ x, Ground (V x)}

theorem Experiments.patch {L : TensorFamily (cluster P G) D} (X : Experiments L H)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hsub : cluster P G ⊆ family S) (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) :
    Patch Q := by
  intro Δ hlo hhi he
  let x : cluster P G := ⟨Q,hQ⟩
  have hy : line Q 1 = 1/2 := by
    have ht := component Q one_pos
    rw [he _ one_pos,Real.one_rpow] at ht
    linarith only [ht]
  have hline (r : ℝ) (hr : 0 < r) : line Q r ≤ line Q 1 * r ^ (-(2*Δ)) := by
    have ht := component Q hr
    rw [he _ hr,neg_mul] at ht
    rw [hy]
    linarith only [ht]
  have hp := X.magnetic x (2*Δ) (by linarith only [hlo]) (by linarith only [hhi])
    (show 0 < line Q 1 by rw [hy]; norm_num) hline
  obtain ⟨Y⟩ := X.geometry x
  exact hp.patch Y hS hg hη hc hC (hsub hQ) Δ hlo hhi he

theorem Plate.Measurements.complete (d : Plate.Measurements (cluster P G) D)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)
    (he : ∀ Q hQ, Plate.Euclidean Q (d.tensor Q hQ))
    {V : cluster P G → Type} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [∀ x, CompleteSpace (V x)]
    {H : ∀ x, Ground (V x)}
    (X : Experiments (d.build hS hg hc hC ho hsub) H) :
    Recorded (d.build hS hg hc hC ho hsub) :=
  d.recorded hS hg hc hC ho hsub he X (X.patch hS hg ho.strict.gap hc hC hsub)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
