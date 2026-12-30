module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Mean
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.Linarith

/-! Difference quotients whose limits have the properties of a first order
response converge to the radial derivative times the mean of the profile.
No convergence is assumed for a general profile. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter MeasureTheory
open scoped Topology

variable {ι : Type*} {l : Filter ι} {Φ : ι → C(Circle, ℝ) → ℝ} {a : ℝ}

/-- Quotients that are asymptotically a first order response. -/
structure Quotient (Φ : ι → C(Circle, ℝ) → ℝ) (l : Filter ι) (a : ℝ) : Prop where
  zero : Tendsto (fun i => Φ i 0) l (𝓝 0)
  mono : ∀ f g : C(Circle, ℝ), f ≤ g → ∀ᶠ i in l, Φ i f ≤ Φ i g
  turn : ∀ c f, Tendsto (fun i => Φ i (turned c f) - Φ i f) l (𝓝 0)
  shift : ∀ f (c : ℝ), Tendsto (fun i => Φ i (f + ContinuousMap.const _ c) - Φ i f) l (𝓝 (c * a))
  move : ∀ f v, Tendsto (fun i => Φ i (f + tilt v) - Φ i f) l (𝓝 0)
  super : ∀ (u f g : C(Circle, ℝ)) (z : Circle) (r s : ℝ), r < s → 0 ≤ f → 0 ≤ g →
    (∀ w, r < dist w z → f w = 0) → (∀ w, dist w z < s → g w = 0) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, Φ i (u+f) + Φ i (u+g) ≤ Φ i (u+f+g) + Φ i u + ε

namespace Quotient

private theorem bounded (h : Quotient Φ l a) (f : C(Circle, ℝ)) :
    ∃ C : ℝ, ∀ᶠ i in l, Φ i f ∈ Set.Icc (-C) C := by
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ z, |f z| ≤ c := by
    obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn ⟨1,Set.mem_univ (1:Circle)⟩
      f.continuous.abs.continuousOn
    exact ⟨|f w|,fun z => hw (Set.mem_univ z)⟩
  have hu := (h.shift 0 c).add h.zero
  have hl := (h.shift 0 (-c)).add h.zero
  simp only [sub_add_cancel, add_zero] at hu hl
  have h₁ := h.mono f (0 + ContinuousMap.const _ c) fun z => by
    change f z ≤ 0 + c
    linarith only [(abs_le.mp (hc z)).2]
  have h₂ := h.mono (0 + ContinuousMap.const _ (-c)) f fun z => by
    change 0 + -c ≤ f z
    linarith only [(abs_le.mp (hc z)).1]
  refine ⟨|c*a|+1,?_⟩
  filter_upwards [h₁,h₂,hu.eventually_lt_const (lt_add_one _),
    hl.eventually_const_lt (sub_one_lt _)] with i h₃ h₄ h₅ h₆
  have h₇ := le_abs_self (c*a)
  exact ⟨by linarith only [h₄,h₆,h₇],by linarith only [h₃,h₅,h₇]⟩

/-- The quotients converge to the derivative times the mean. -/
theorem tendsto (h : Quotient Φ l a) (μ : Measure Circle) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (f : C(Circle, ℝ)) :
    Tendsto (fun i => Φ i f) l (𝓝 (a * ∫ z, f z ∂μ)) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.mpr fun U hU => ?_
  have hlim (f : C(Circle, ℝ)) : ∃ A : ℝ, Tendsto (fun i => Φ i f) U (𝓝 A) := by
    obtain ⟨C,hC⟩ := h.bounded f
    obtain ⟨A,_,hA⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun i => Φ i f)
      (le_principal_iff.mpr (hU hC))
    exact ⟨A,hA⟩
  choose A hA using hlim
  have hs : Slope A a := by
    refine ⟨tendsto_nhds_unique (hA 0) (h.zero.mono_left hU),fun f g hfg => ?_,fun c f => ?_,
      fun f c => ?_,fun f v => ?_,fun u f g z r s hr hf hg hz hd => ?_⟩
    · exact le_of_tendsto_of_tendsto (hA f) (hA g) (hU (h.mono f g hfg))
    · exact sub_eq_zero.mp (tendsto_nhds_unique ((hA _).sub (hA f)) ((h.turn c f).mono_left hU))
    · have he := tendsto_nhds_unique ((hA _).sub (hA f)) ((h.shift f c).mono_left hU)
      linarith only [he]
    · exact sub_eq_zero.mp (tendsto_nhds_unique ((hA _).sub (hA f)) ((h.move f v).mono_left hU))
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      exact le_of_tendsto_of_tendsto ((hA _).add (hA _)) (((hA _).add (hA u)).add_const ε)
        (hU (h.super u f g z r s hr hf hg hz hd ε hε))
  rw [← hs.mean μ f]
  exact hA f

end Quotient
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
