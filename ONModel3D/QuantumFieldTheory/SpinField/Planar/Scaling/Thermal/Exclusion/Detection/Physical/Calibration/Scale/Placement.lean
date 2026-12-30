module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Core.Limit
import Mathlib.Tactic.Linarith

/-! Place both signs of one disk operator on the original lattice
and obtain a total family of exterior preparations on a distant
disk. Both use the same rounded square. -/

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

open Thermal.Exclusion.Detection.Positive (size)
open Positive.Disk.Split (Operator actual Total)
open Positive.Disk.Cone (Acts)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open Metric
open Scale (shell distant)
open Edge (rowOn_of_window)

variable {M : ℕ → ℕ} {a : ℝ}
    (hM : Tendsto (fun i => (M i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (ha : 0 < a) (hd : ∀ i, 1 ≤ size a (M i))

private theorem portion_support (t : ℕ → ℝ) (b : ℂ) (r : ℝ) (p : Index)
    (v : UniqueCFT.Entropy.Sweep.Site) (hv : v ∈ portion t (ball b r) p.1 p.2.1) :
    Plane.samplePoint t p.1 v ∈ closedBall b r := by
  classical
  unfold portion at hv
  exact ball_subset_closedBall (Finset.mem_filter.mp hv).2

include hM ha

theorem Coordinates.exterior (c : Coordinates (P := P) hν hW ht F j) (hj : Realizes (Θ) P j)
    {o : P.E} (ho : j o = Ω)
    (hc : Cyclic (N (ball (distant a) a)) Ω) : Total F hd := by
  refine c.total hj ho isOpen_ball hc fun X hX => ?_
  have hb := rowOn_of_window hW (isCompact_closedBall (distant a) a)
    (.of_forall (portion_support t _ _)) hX
  filter_upwards [hb,Scale.far ht hM ha] with i hi he
  exact Angle.remote hν (hd i) hW hi he

theorem Coordinates.interior [CompleteSpace P.E]
    (c : Coordinates (P := P) hν hW ht F j) (hj : Realizes (Θ) P j)
    (hD : closedBall 0 a ⊆ D)
    {A : P.E →L[ℝ] P.E} (hA : ‖A‖ ≤ 1) (hp : ∀ x ∈ P.positive, A x ∈ P.positive)
    {B : H →L[ℂ] H} (hb : B ∈ N (ball 0 a)) (he : ∀ x, j (A x) = B (j x)) :
    ∃ Y : ∀ i, Operator (shell t D i (size a (M i))), Acts F (fun i => actual (hd i) (Y i)) A := by
  classical
  obtain ⟨X,hX,hb',h₁⟩ := c.local_action hj isOpen_ball hA hp hb he
  have h₂ := rowOn_of_window hW (isCompact_closedBall (0 : ℂ) a)
    (.of_forall (portion_support t _ _)) hX
  have hw : ∀ᶠ i in U, ∃ Y : Operator (shell t D i (size a (M i))),
      actual (hd i) Y = reduction hν W X i := by
    filter_upwards [h₂,Scale.near ht hM ha (show a < 2*a by linarith)] with i hi ht'
    refine Core.row_actual hν hW (hd i) hi ?_ hb'
    intro v hv
    have hm := (Edge.mem_frame t i _ _ v).mp hv
    have hn := mem_closedBall_zero_iff.mp hm
    have hd' := ht' v ((Complex.abs_re_le_norm _).trans hn) ((Complex.abs_im_le_norm _).trans hn)
    exact ⟨hd',Scale.shell_inside (hD hm) hd'⟩
  let zero (i : ℕ) : Operator (shell t D i (size a (M i))) :=
    ⟨fun _ => 0,aestronglyMeasurable_const,fun _ => norm_zero.le.trans zero_le_one⟩
  let Y (i : ℕ) := if h : ∃ Z : Operator (shell t D i (size a (M i))),
      actual (hd i) Z = reduction hν W X i then h.choose else zero i
  refine ⟨Y,acts_congr h₁ ?_⟩
  filter_upwards [hw] with i hi
  rw [show Y i = hi.choose from dite_eq_left hi]
  exact hi.choose_spec.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
