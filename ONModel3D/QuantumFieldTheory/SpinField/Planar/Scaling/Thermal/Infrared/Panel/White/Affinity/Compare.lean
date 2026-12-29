module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Definition

/-! Compare two tested tables using both reflection records, retaining the common radial coupling in every pin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Uncolored hiding spin
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Shift (Pair Test)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity (Orbit Condition spin)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery (Bound ratio probe_continuous probe_left probe_right)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm (Bad Diagram)
open Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal (pin)
open Length (in_band)
open Law

variable {Λ A B U V I O : Finset Site} {F : Pair}

variable {δ : ℝ} (β : Length.Band)

private theorem reverse_response (hc : Thermal.Infrared.Arm.Response β Λ A B δ) :
    Thermal.Infrared.Arm.Response β Λ B A δ := by
  intro t ht
  rw [Angle.cross_swap]
  exact hc t ht

private theorem pin_condition (hd : Disjoint A B)
    (ho : Orbit (region Λ A) (region Λ B) (density β Λ) δ)
    (hc : Thermal.Infrared.Arm.Response β Λ A B δ) :
    Condition (region Λ A) (region Λ B) (Angle.start Λ) (Angle.stop Λ)
      (fun _ => (β:ℝ)) (δ^2) := by
  intro q hq a z
  refine pin (region_disjoint hd) (fun _ => (in_band β.property).1.le)
    ho ?_ hq a z
  intro t ht
  rw [Angle.pinField_region, Angle.pinField_region]
  exact hc t ht

theorem compare (h : Bound δ) (hd : Diagram Λ A B U V I O)
    (hl : Orbit (region Λ A) (region Λ B) (density β Λ) δ)
    (hr : Orbit (region Λ B) (region Λ A) (density β Λ) δ)
    (hc : Thermal.Infrared.Arm.Response β Λ A B δ)
    (u : BondState A) (v : BondState B) (h₁ : ¬ Bad U I u) (h₂ : ¬ Bad V O v)
    (hf : Test U V F) (hp : ∀ σ τ, 0 ≤ F σ τ) :
    let μ := XY.freeLaw (β:ℝ) Λ
    |coupled β μ u v F - separate β μ u v F| ≤ 64 * δ^2 * separate β μ u v F := by
  intro μ
  obtain ⟨w,f,i,hi,hf',hl'⟩ := Table.record β hd.left hd.src hd.src_ne u h₁
  obtain ⟨z,g,j,hj,hg',hr'⟩ := Table.record β hd.right hd.dst hd.dst_ne v h₂
  have hq := h (region_disjoint hd.disjoint) (fun e _ => hd.sep e betaChi_pos.ne')
    (fun _ => (in_band β.property).1.le) (fun e _ => hd.edge_left e betaChi_pos.ne')
    (fun e _ => hd.edge_right e betaChi_pos.ne') hl hr (pin_condition β hd.disjoint hl hc)
    (pin_condition β hd.disjoint.symm hr (reverse_response β hc)) hl' hr' hi hj
    (probe_continuous Λ w z hf) (fun _ _ => hp _ _)
    (probe_left w z hf (hd.inner.trans hd.left) hf')
    (probe_right w z hf (hd.outer.trans hd.right) hg') (w⁻¹*z)
  rw [coupled_eq β u v w z i hd.left hd.right hd.inner hd.outer hd.disjoint hf,
    separate_eq β u v w z hd.left hd.right hd.inner hd.outer hf]
  exact ratio (total_positive β Λ) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity
end
