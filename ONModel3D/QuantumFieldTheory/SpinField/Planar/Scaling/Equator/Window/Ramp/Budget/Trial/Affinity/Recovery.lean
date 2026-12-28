module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery.Compare
import Mathlib.Tactic.Linarith

/-! Recover the comparison of two lattice bond tables from
the angular estimate. Empty test supports always give admissible
records and supply the required bound for the constant test. -/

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

private theorem empty_test : Test ∅ ∅ (fun _ _ => 1) :=
  ⟨continuous_const,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

private theorem clear (u : BondState A) : ¬ Arm.Bad ∅ I u := by
  intro h
  obtain ⟨i,hi,_⟩ := h 0
  exact Finset.notMem_empty i hi

private theorem erase (h : Arm.Diagram Λ A B U V I O) : Arm.Diagram Λ A B ∅ ∅ I O :=
  ⟨h.left,h.right,Finset.empty_subset _,Finset.empty_subset _,h.src,h.dst,h.src_ne,h.dst_ne,
    h.disjoint,h.sep,h.edge_left,h.edge_right⟩

private theorem twice {δ a b : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1/16)
    (hb : 0 ≤ b) (h : |a-b| ≤ 64 * δ^2 * b) : a ≤ 2*b := by
  have hc : 64 * δ^2 ≤ 1 := by
    linarith only [pow_le_pow_left₀ hδ hs 2]
  linarith only [(le_abs_self _).trans h,mul_le_mul_of_nonneg_right hc hb]

theorem estimate (h : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1/16 → Bound δ) : Arm.Estimate := by
  intro Λ A B U V I O hd δ hδ hs W hl hr hc μ u v
  have hp : Bound δ := h δ hδ hs
  constructor
  · refine twice hδ hs ?_ (hp.compare (erase hd) hl hr hc u v (clear _) (clear _)
      empty_test (fun _ _ => zero_le_one))
    exact integral_nonneg fun σ => integral_nonneg fun τ =>
      mul_nonneg (mul_nonneg (kernel_nonneg u σ) (kernel_nonneg v τ)) zero_le_one
  intro hu hv F hf hn
  exact hp.compare hd hl hr hc u v hu hv hf hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
