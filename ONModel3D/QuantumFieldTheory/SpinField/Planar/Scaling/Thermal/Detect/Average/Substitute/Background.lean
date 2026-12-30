module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Residue.Weight
import Mathlib.Tactic.Linarith

/-! Use an event budget with an arbitrary initial Gaussian panel, in
every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open scoped Real

variable (β) in
/-- The initial experiment pins J, observes Y and will be charged
for information about W. The comparison history may also reveal
angles, Gaussian labels and trial answers supported by J and W.
Any part of the terminal already pinned in J is harmless. -/
structure Background (ν : Channel.State) (U J P W L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (Y : Panel) : Prop where
  frame : Frame β ν U P L Z D A
  room : J ∪ W ⊆ U
  old : J ⊆ L
  inside : L ∪ Z ⊆ J ∪ W
  terminal : Disjoint P W
  kept : Bridge.tags Y ⊆ D
  white : ∀ j ∈ D \ Bridge.tags Y, j.1 ∈ J ∪ W
  trial : ∀ j ∈ A, j.2.1 ⊆ J ∪ W

variable {Y : Panel} {C : ℝ} {E : Set Magnetic.Sample}

theorem centered_event (ν : Channel.State) (X : ℝ) (U J P W : Finset Site)
    (A : Finset Magnetic.Tag) (Y : Panel) (hc : 0 ≤ C)
    (h : ∀ B : Set White.Sample, (∫ q in B, max (Centered.increment β ν X U J P W Y q) 0
      ∂White.law ν X) ≤ C * √((White.law ν X).real B)) (E : Set Magnetic.Sample) :
    (∫ p in E, Centered.increment β ν X U J P W Y p.1 ∂Magnetic.law ν X A) ≤
      C * √((Magnetic.law ν X A).real E) := by
  have hp := Magnetic.marginal ν X A
  have hi : Integrable (Centered.increment β ν X U J P W Y) (White.law ν X) :=
    (((White.log_integrable ..).add (White.log_integrable ..)).sub
      (White.log_integrable ..)).sub (White.log_integrable ..)
  have hm : Measurable (Centered.increment β ν X U J P W Y) :=
    ((((White.measurable_density ..).log).add (White.measurable_density ..).log).sub
      (White.measurable_density ..).log).sub (White.measurable_density ..).log
  have hu := hi.sup (integrable_const (0 : ℝ))
  apply le_trans _ (event hp (hm.max measurable_const) hu hc h E)
  exact integral_mono (hp.integrable_comp_of_integrable hi).restrict
    (hp.integrable_comp_of_integrable hu).restrict fun _ => le_max_left _ _

namespace Background
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Background

variable (s : Background β ν U J P W L Z D A Y)

include s

private theorem next (V : Finset Site) (hv : V ⊆ J ∪ W) :
    P \ J ⊆ U \ V := by
  intro x hx
  obtain ⟨hp,hj⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨s.frame.target hp, fun he => ?_⟩
  exact (mem_union.mp (hv he)).elim hj (disjoint_left.mp s.terminal hp)

theorem start : History β ν U J (P \ J) (Bridge.tags Y) ∅ :=
  ⟨s.frame.before.window, subset_union_left.trans s.room, s.next J subset_union_left,
    fun j hj => s.frame.before.white j (s.kept hj), by simp⟩

theorem middle (V : Finset Site) (hv : V ⊆ J ∪ W) : History β ν U V (P \ J) D A :=
  ⟨s.frame.before.window, hv.trans s.room, s.next V hv, s.frame.before.white, s.frame.before.trial⟩

/-- Two changes of forecast suffice, one at the start and one
after adjoining the fresh wall. The charge for the initial experiment
is exactly the one on the original Gaussian data. -/
theorem event (X : ℝ) (hc : 0 ≤ C)
    (h : ∀ B : Set White.Sample, (∫ q in B, max (Centered.increment β ν X U J P W Y q) 0
      ∂White.law ν X) ≤ C * √((White.law ν X).real B)) (E : Set Magnetic.Sample) :
    (∫ p in E, gain β ν X U L P Z D A p ∂Magnetic.law ν X A) ≤
      (C + 4) * √((Magnetic.law ν X A).real E) := by
  have h₀ := (s.middle L (subset_union_left.trans s.inside)).shorter_event
    s.start s.old s.kept (empty_subset _) X E
  have h₁ := (s.middle (J ∪ W) (Subset.refl _)).shorter_event
    (s.middle (L ∪ Z) s.inside) s.inside (Subset.refl _) (Subset.refl _) X E
  have h₂ := centered_event ν X U J P W A Y hc h E
  simp only [centered_eq ν X U P Y s.kept s.white s.trial] at h₂
  rw [integral_sub (forecast_integrable ..).restrict (forecast_integrable ..).restrict] at h₂
  simp only [gain_eq, ← forecast_fresh ν X U P D A s.old,
    ← forecast_fresh ν X U P D A (s.old.trans (subset_union_left (s₂ := Z)))]
  rw [integral_sub (forecast_integrable ..).restrict (forecast_integrable ..).restrict]
  linarith only [h₀,h₁,h₂]

theorem charge (e : Exclusion L Z D A E) (X : ℝ) (hc : 0 ≤ C)
    (h : ∀ B : Set White.Sample, (∫ q in B, max (Centered.increment β ν X U J P W Y q) 0
      ∂White.law ν X) ≤ C * √((White.law ν X).real B))
    (he : (Magnetic.law ν X A).real E ≤ 1/25) :
    Integrable (s.frame.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.frame.overhead E X p ∂Magnetic.law ν X A) ≤
      (C + 5) * √((Magnetic.law ν X A).real E) := by
  obtain ⟨hi,ht⟩ := s.frame.charge e X (s.event X hc h E)
  have hx : 0 ≤ (Magnetic.law ν X A).real E := measureReal_nonneg
  have hs : 5 * (Magnetic.law ν X A).real E ≤ √((Magnetic.law ν X A).real E) :=
    (Real.le_sqrt (by positivity) hx).mpr (by linarith only [mul_le_mul_of_nonneg_left he hx])
  exact ⟨hi, by linarith only [ht, hs]⟩

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
