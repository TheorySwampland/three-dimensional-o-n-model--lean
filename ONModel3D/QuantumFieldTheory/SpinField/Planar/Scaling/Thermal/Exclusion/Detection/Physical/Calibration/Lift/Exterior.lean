module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Preparation
import Mathlib.Tactic.Linarith

/-! An exterior cyclic algebra gives all the required real vacuum
preparations once disjoint lattice patches commute with the disk. -/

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

open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic Conjugation)
open Positive.Disk.Split (Outside Total Preparation)

private theorem real_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : Conjugation E) {x : E} (hx : C.act x = x) (y : E) :
    ‖x - (1/2 : ℂ) • (y + C.act y)‖ ≤ ‖x-y‖ := by
  have he : ‖x - C.act y‖ = ‖x-y‖ := by
    conv_lhs => rw [← hx,← map_sub,C.act.norm_map]
  have h : x - (1/2 : ℂ) • (y + C.act y) = (1/2 : ℂ) • ((x-y) + (x-C.act y)) := by module
  rw [h,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith only [norm_add_le (x-y) (x-C.act y),he]

theorem Coordinates.total {d : ℕ → ℕ} {hd : ∀ i, 1 ≤ d i}
    (c : Coordinates (P := P) hν hW ht F j) (hj : Realizes (Θ) P j)
    {o : P.E} (ho : j o = Ω) (hD : IsOpen D) (hc : Cyclic (N D) Ω)
    (hf : ∀ X, Wave.On V (portion t D) X → ∀ᶠ i in U, Outside (hd i) (reduction hν W X i)) :
    Total F hd := by
  have : Nontrivial H := physical_nontrivial hν hW ht
  intro x
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨_,⟨B,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp (hc (j x)) ε he
  obtain ⟨X,hX,h⟩ := Lift.bounded (nested_le U hW) (.of_forall (portion_fit t D))
    (portion_localized hν hW ht hD) B.property
  let w := B.val Ω
  obtain ⟨y,hy⟩ := hj.onto _ (coordinates_real (hW := hW) w)
  let R : Positive.Disk.Split.Preparation F hd := {
    op := reduction hν W X
    bound := ⟨X.property.choose,(norm_nonneg _).trans (X.property.choose_spec (0,0,0)),
      .of_forall (reduction_norm hν W X X.property.choose_spec)⟩
    outside := hf X hX
    carries := c.carries hj.onto (fun a => ⟨_,h a⟩) }
  have hw : Ultra.operator V X (J (j o)) = J w := by rw [ho,h]
  refine ⟨y,⟨R,c.reduces hw hy (c.vacuum ho)⟩,?_⟩
  have hsub : j (x-y) = j x - j y := by
    rw [eq_sub_iff_add_eq,← hj.add,sub_add_cancel]
  rw [dist_eq_norm,← hj.norm,hsub,hy]
  exact (real_slice (Θ) (hj.fixed x) w).trans_lt (by rwa [dist_eq_norm] at hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
