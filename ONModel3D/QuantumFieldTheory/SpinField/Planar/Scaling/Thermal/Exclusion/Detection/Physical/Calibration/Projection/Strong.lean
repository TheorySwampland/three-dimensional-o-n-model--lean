module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Select
import Mathlib.Tactic.Choose

/-! The same nonnegative columns realize the reset strongly on
all physical vectors. Their diagonal choice uses a countable dense
subset of the real fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le realize)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Member)
open Positive.Disk.Split (Mask Column actual norm_actual)
open Planar.Recovery.Plane.Arm.Product.Reset (reset reset_norm reset_self)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht} {a : ℕ → Critical.Spacing}
    {X Z : Set ℂ} {v : ℕ → State} {x : P.E}

open TopologicalSpace (SeparableSpace denseSeq denseRange_denseSeq)

variable [SeparableSpace (Hilbert hν (nested_le U hW) ht)]

private theorem separable (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j) :
    SeparableSpace P.E := by
  have hj' : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    have he : j (x-y) = j x - j y := by
      apply eq_sub_of_add_eq
      rw [← hj.add,sub_add_cancel]
    rw [dist_eq_norm,← he,hj.norm,dist_eq_norm]
  exact hj'.isEmbedding.separableSpace

theorem choose_columns (hu : (U : Filter ℕ) ≤ atTop) (c : Coordinates (P := P) hν hW ht F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j) (hz : Disjoint X Z)
    (hr : ∀ w, ∃ u, Ultra.operator V (reset a X Z hz) (J w) = J u)
    {d : ℕ → ℕ} {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}
    (h : Candidates U W S hd (reduction hν W (reset a X Z hz))) :
    ∃ u : ∀ i, Column (S i), (∀ i, (u i).Nonneg) ∧
      ∀ v, Member F v → Tendsto (fun i => dist (actual (hd i) (u i).project (v i))
        (reduction hν W (reset a X Z hz) i (v i))) U (𝓝 0) := by
  let : SeparableSpace P.E := separable (hW := hW) hj
  let z := denseSeq P.E
  choose v hv using fun k => represented c (z k)
  let R := reduction hν W (reset a X Z hz)
  have he (k : ℕ) : Tendsto (fun i =>
      ⟪v k i,R i (v k i)⟫_ℝ - ⟪R i (v k i),R i (v k i)⟫_ℝ) U (𝓝 0) := by
    obtain ⟨y,hy,hh⟩ := applies c hj hz hr (hv k)
    have hp := ((hv k).pair hy).sub (hy.pair hy)
    rw [hh,sub_self] at hp
    exact hp
  obtain ⟨u,hp,hs⟩ := select hu h v he
  exact ⟨u,hp,fun _ h' => by_density z (denseRange_denseSeq _) v hv
    (fun _ => norm_actual _ _) (reduction_norm hν W _ (reset_norm _ _ _ _)) hs h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
