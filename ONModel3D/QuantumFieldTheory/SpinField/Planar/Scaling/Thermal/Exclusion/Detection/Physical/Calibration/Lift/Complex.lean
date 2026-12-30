module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Patch

/-! Order-preserving real contractions coming from a local complex
algebra have genuine simultaneous readings of both signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le realize localNet)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Purity (Realizes)
open Equator.Rigid.Special.Axis.Purity.Insert (portion portion_fit portion_localized)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W
local notation "N" => localNet hν (nested_le U hW) ht
local notation "Ω" => Plane.origin hν (nested_le U hW) ht

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht} {D : Set ℂ}
    [TopologicalSpace.SeparableSpace (Hilbert hν (nested_le U hW) ht)]

open Positive.Disk.Cone (Acts)

theorem physical_nontrivial (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) :
    Nontrivial (Hilbert hν (nested_le U hW) ht) := by
  refine ⟨Plane.origin hν (nested_le U hW) ht,0,fun he => ?_⟩
  have h := Plane.origin_norm hν (nested_le U hW) ht
  rw [he,norm_zero] at h
  exact zero_ne_one h

theorem Coordinates.local_action [CompleteSpace P.E] (c : Coordinates (P := P) hν hW ht F j)
    (hj : Realizes (Θ) P j) (hD : IsOpen D)
    {A : P.E →L[ℝ] P.E} (ha : ‖A‖ ≤ 1) (hp : ∀ x ∈ P.positive, A x ∈ P.positive)
    {B : H →L[ℂ] H} (hb : B ∈ N D) (he : ∀ x, j (A x) = B (j x)) :
    ∃ X : Ultra.operators Wave.Layer, Wave.On V (portion t D) X ∧
      (∀ p, ‖X.val p‖ ≤ 1) ∧ Acts F (reduction hν W X) A := by
  have : Nontrivial H := physical_nontrivial hν hW ht
  obtain ⟨X,hX,hb',hf,hg⟩ := Lift.contractive (nested_le U hW)
    (.of_forall (portion_fit t D)) (portion_localized hν hW ht hD) hb (Lift.complex_bound hj he ha)
  refine ⟨X,hX,hb',c.acts (fun x => ?_) (fun x => ?_) hp⟩
  · rw [hf,he]
  rw [hg,Lift.complex_adjoint hj he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
