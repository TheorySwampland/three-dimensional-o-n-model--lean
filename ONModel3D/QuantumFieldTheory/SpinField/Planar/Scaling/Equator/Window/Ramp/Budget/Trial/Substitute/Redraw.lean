module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Changing the joint law by the original information density retains
the old true record, the exact observation window, and all its private
magnetic and Gaussian channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill law base)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

/-- Density of the true terminal given only the original record. -/
def initial (ν : Channel.State) (J P : Finset Site) (p : Sample) :=
  actual ν (J ∪ P) p.1.1 / actual ν J p.1.1

theorem initial_pos (ν : Channel.State) (J P : Finset Site) (p : Sample) :
    0 < initial ν J P p := div_pos (positive ..) (positive ..)

theorem initial_measurable (ν : Channel.State) (J P : Finset Site) :
    Measurable (initial ν J P) :=
  ((continuous_actual ν _).measurable.comp measurable_fst.fst).div
    ((continuous_actual ν _).measurable.comp measurable_fst.fst)

theorem fill_same {H : Finset Site} (hd : Disjoint P H)
    (p : Sample) (y : Pattern 2 P) (i : Site) (hi : i ∈ H) :
    (fill P (p,y)).1.1 i = p.1.1 i := by
  have hh := disjoint_left.mp hd.symm hi
  simp [fill,White.fill,fillRegion,hh]

theorem fill_union {H : Finset Site} {p q : Sample}
    (h : ∀ i ∈ H, p.1.1 i = q.1.1 i) (y : Pattern 2 P) (i : Site) (hi : i ∈ H ∪ P) :
    (fill P (p,y)).1.1 i = (fill P (q,y)).1.1 i := by
  by_cases h' : i ∈ P
  · simp [fill,White.fill,fillRegion,h']
  simp [fill,White.fill,fillRegion,h',h i ((mem_union.mp hi).resolve_right h')]

theorem actual_eq (ν : Channel.State) {p q : Sample}
    (h : ∀ i ∈ J, p.1.1 i = q.1.1 i) :
    actual ν J p.1.1 = actual ν J q.1.1 :=
  congrArg (windowDensity 2 J (betaChi, ν)) (show read J p.1.1 = read J q.1.1 from funext fun i => h _ i.property)

theorem initial_fill_eq (ν : Channel.State) {p q : Sample}
    (h : ∀ i ∈ J, p.1.1 i = q.1.1 i) (y : Pattern 2 P) :
    initial ν J P (fill P (p,y)) = initial ν J P (fill P (q,y)) := by
  have he := fill_union h y
  exact congrArg₂ (· / ·) (actual_eq ν (p := fill P (p,y)) (q := fill P (q,y)) he)
    (actual_eq ν (p := fill P (p,y)) (q := fill P (q,y)) (fun i hi => he i (mem_union_left _ hi)))

theorem increment_measurable (ν : Channel.State) (J P W : Finset Site) :
    Measurable (increment ν J P W) := by
  have hm (K : Finset Site) : Measurable (info ν K W) :=
    (((continuous_actual ν (K ∪ W)).measurable.log).sub
      (continuous_actual ν K).measurable.log).sub (continuous_actual ν W).measurable.log
  exact (hm _).sub (hm _)

theorem increment_eq (ν : Channel.State) (J P W : Finset Site) (p : Sample) :
    increment ν J P W p.1.1 = Real.log (initial ν (J ∪ W) P p / initial ν J P p) := by
  rw [Real.log_div (initial_pos ..).ne' (initial_pos ..).ne']
  simp only [initial, Real.log_div (positive ..).ne' (positive ..).ne', increment, info,
    show J ∪ W ∪ P = J ∪ P ∪ W by ac_rfl]
  ring

/-- Reweighting by the inverse original information density removes
the dependence on the terminal beyond J, leaving the same noise rows. -/
theorem redraw_weight (hd : ∀ j ∈ D, j.1 ∈ J ∪ W)
    (ha : ∀ j ∈ A, j.2.1 ⊆ J ∪ W) (hp : Disjoint P (J ∪ W))
    (ν : Channel.State) (X : ℝ) (p : Sample) (y : Pattern 2 P) :
    Real.exp (-increment ν J P W (fill P (p,y)).1.1) *
      Magnetic.weight ν X (J ∪ W ∪ P) D A (fill P (p,y)) =
      initial ν J P (fill P (p,y)) * Magnetic.weight ν X (J ∪ W) D A p := by
  let q := fill P (p,y)
  have hs : ∀ i ∈ J ∪ W, q.1.1 i = p.1.1 i := fill_same hp p y
  have ht : (∑ j ∈ D, White.entry X j q.1) = ∑ j ∈ D, White.entry X j p.1 :=
    sum_congr rfl fun j hj => White.entry_on (hs _ (hd j hj)) rfl
  have hf : Magnetic.factor A q = Magnetic.factor A p := Magnetic.factor_on ha hs (fun _ _ => rfl)
  change Real.exp (-increment ν J P W q.1.1) * Magnetic.weight ν X (J ∪ W ∪ P) D A q = _
  rw [increment_eq ν _ _ _ q, Real.exp_neg, Real.exp_log
    (div_pos (initial_pos ..) (initial_pos ..))]
  unfold Magnetic.weight White.weight
  rw [ht, hf, inv_div, show initial ν (J ∪ W) P q =
    actual ν (J ∪ W ∪ P) q.1.1 / actual ν (J ∪ W) p.1.1 from
      congrArg (actual ν (J ∪ W ∪ P) q.1.1 / ·) (actual_eq ν (p := q) (q := p) hs)]
  have hb := positive ν (J ∪ W ∪ P) q.1.1
  have hc := positive ν (J ∪ W) p.1.1
  change _ = initial ν J P q * _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
