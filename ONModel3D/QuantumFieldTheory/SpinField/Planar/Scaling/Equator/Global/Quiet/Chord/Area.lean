module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Cost
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Pay for the entire sweep on the same ordered strip at every
lattice scale, using the power estimate only on its two end margins. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Filter MeasureTheory Loop.Probe

variable {p N t u b M a C α : ℝ} {j : End} {S : Finset Sweep.Site → ℝ}

theorem panel_budget (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hα : 0 < α) (h : Shoulder.Estimate S .curved α) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {p N : ℝ} (hp : Small p)
      (hb : p ≤ 1/100000) (hN : 0 < N) (j : End), 160*p ≤ δ →
      (panel hp hb hN j).price S ≤ C := by
  obtain ⟨δ,C,hδ,hC,hq⟩ := Strip.bound hs he hα h
  refine ⟨δ,C,hδ,hC,?_⟩
  intro p N hp hb hN j hd
  have ho := (ordered p j).le
  have hl : left p j ∈ range p j := left_mem_Icc.mpr ho
  have hr : right p j ∈ range p j := right_mem_Icc.mpr ho
  exact hq (span_pos hp hN) (roof_smooth hp hb hN hl) (roof_smooth hp hb hN hr)
    (fun _ hx => roof_mono hp hb hN hl hr ho hx)
    (fun _ hx => clearance hp hb hN hd hl hr hx)

theorem speed (hp : Small p) : 0 < 1 - cos (p/200) :=
  Front.speed_pos (by linarith only [hp.pos]) (by linarith only [hp.bound,pi_gt_three])

theorem radial (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (h : (panel hp hb hN j).price S ≤ C)
    {f : ℝ → ℝ} (hf : IntegrableOn (fun r => r*f r) (Ioo (N*left p j) (N*right p j)))
    (hle : ∀ r ∈ Ioo (N*left p j) (N*right p j),
      (1-cos (p/200)) * f r ≤ (panel hp hb hN j).slice S r) :
    (∫ r in Ioo (N*left p j) (N*right p j), r*f r) ≤ C/(1-cos (p/200)) := by
  have hl := hp.positive (show left p j ∈ range p j from left_mem_Icc.mpr (ordered p j).le)
  have hl' := mul_pos hN hl
  rw [le_div_iff₀' (speed hp),← integral_const_mul]
  refine (setIntegral_mono_on (hf.const_mul _) ((panel hp hb hN j).slice_integrable
    hs.site hl' _) measurableSet_Ioo ?_).trans (((panel hp hb hN j).area hs he hl' _).trans h)
  intro r hr
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hle r hr) (hl'.trans hr.1).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
