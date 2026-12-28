module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Pin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono

/-! Use one good record on each side. The two angular axes are
independent and only their relative rotation enters the comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState kernel kernel_nonneg kernel_support continuous_kernel)
open Stress.Fixed.Gap.Arm.Uncolored renaming spin → lattice
open Shift (Pair Test)

variable {Λ A B U V I O : Finset Site} {F : Pair}

variable {δ : ℝ}

theorem pin_condition (hd : Disjoint A B)
    (ho : Orbit (region Λ A) (region Λ B) (density Λ) δ)
    (hc : Angle.UniformCross Λ A B δ) :
    Condition (region Λ A) (region Λ B) (Angle.start Λ) (Angle.stop Λ)
      (fun _ => betaChi) (δ^2) := by
  intro q hq a z
  refine Orthogonal.pin (region_disjoint hd) (fun _ => betaChi_pos.le)
    ho ?_ hq a z
  intro t ht
  rw [Angle.pinField_region, Angle.pinField_region]
  exact hc t ht

theorem cross_reverse (hc : Angle.UniformCross Λ A B δ) : Angle.UniformCross Λ B A δ := by
  intro t ht
  rw [Angle.latticeCross_swap]
  exact hc t ht

theorem Bound.compare (h : Bound δ) (hd : Arm.Diagram Λ A B U V I O)
    (hl : Orbit (region Λ A) (region Λ B) (density Λ) δ)
    (hr : Orbit (region Λ B) (region Λ A) (density Λ) δ)
    (hc : Angle.UniformCross Λ A B δ)
    (u : BondState A) (v : BondState B) (h₁ : ¬ Arm.Bad U I u) (h₂ : ¬ Arm.Bad V O v)
    (hf : Test U V F) (hp : ∀ σ τ, 0 ≤ F σ τ) :
    let μ := XY.freeLaw betaChi Λ
    |coupled μ u v F - separate μ u v F| ≤ 64 * δ^2 * separate μ u v F := by
  intro μ
  obtain ⟨w,f,i,hi,hf',hl'⟩ := Arm.record hd.left hd.inner hd.src hd.src_ne u h₁
  obtain ⟨z,g,j,hj,hg',hr'⟩ := Arm.record hd.right hd.outer hd.dst hd.dst_ne v h₂
  have hq := h (region_disjoint hd.disjoint) hd.sep (fun _ => betaChi_pos.le)
    hd.edge_left hd.edge_right hl hr (pin_condition hd.disjoint hl hc)
    (pin_condition hd.disjoint.symm hr (cross_reverse hc)) hl' hr' hi hj
    (probe_continuous Λ w z hf) (fun _ _ => hp _ _)
    (probe_left w z hf (hd.inner.trans hd.left) hf')
    (probe_right w z hf (hd.outer.trans hd.right) hg') (w⁻¹*z)
  rw [coupled_eq u v w z i hd.left hd.right hd.inner hd.outer hd.disjoint hf,
    separate_eq u v w z hd.left hd.right hd.inner hd.outer hf]
  exact ratio (total_positive Λ) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
