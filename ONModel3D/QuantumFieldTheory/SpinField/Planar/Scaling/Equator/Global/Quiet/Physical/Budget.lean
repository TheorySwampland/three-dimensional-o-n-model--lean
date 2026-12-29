module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pay both the error of removing the closed strip from the lattice
and the full gain on that strip by the same wider open slit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Price (Shape slit)
open Arm.Slot (charge)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Finset Sweep.Site → ℝ}
    {R r d L ε : ℝ} {b : Prop} {A B T : Set ℂ}

theorem read_eq (S : Finset Sweep.Site → ℝ) (hL : 0 < L)
    (hb : Sweep.Window B) (ha : Sweep.Window A) (ht : Sweep.Window T) :
    Curve.reading S L B A T = charge S (magnify L A) (magnify L B) (magnify L T) :=
  (Curve.sample_eq S hL hb ha ht).2.symm

private theorem charge_closed (hs : Submodular S) (g : Shape R r d b A B T)
    {v : ℝ} (hv : 0 < v)
    (h : charge S (A ∪ T) (B \ slit B (2*v)) (slit B (2*v)) ≤ ε) :
    |charge S A B T - charge S A (retain B v) T| ≤ ε ∧
      charge S (A ∪ T) (retain B v) (B \ retain B v) ≤ ε := by
  have hw := g.base.sdiff (retain_window g.base v)
  have hh := Opening.charge_mono hs (g.first.union g.last) g.base hw
    (Opening.window_slit g.base (2*v)) (disjoint_union_left.mpr ⟨g.left,g.right⟩)
    (outer_sub B hv) inter_subset_left
  have hh' := Opening.change_le hs g.first g.base g.last hw g.left g.right sdiff_subset
  have he : B \ (B \ retain B v) = retain B v := by
    have := retain_sub B v
    ext
    grind
  rw [he] at hh hh'
  exact ⟨hh'.trans (hh.trans h),hh.trans h⟩

theorem scale_diff (hL : 0 < L) (A B : Set ℂ) :
    magnify L (A \ B) = magnify L A \ magnify L B :=
  image_sdiff (smul_right_injective ℂ hL.ne') _ _

theorem scale_union (L : ℝ) (A B : Set ℂ) :
    magnify L (A ∪ B) = magnify L A ∪ magnify L B :=
  image_union ..

theorem budget (hν : IsFreeBoundaryState betaChi ν) (g : Shape R r d b A B T)
    (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ v ∈ Ioo (0:ℝ) w, v < d*r ∧ ∀ᶠ L : ℝ in atTop,
      |Curve.reading (entropy ν) L B A T - Curve.reading (entropy ν) L (retain B v) A T| ≤ ε ∧
        Curve.reading (entropy ν) L (retain B v) (A ∪ T) (B \ retain B v) ≤ ε := by
  obtain ⟨u,hu,h⟩ := Opening.width hν g.width.1 hε
  have hr := g.positive
  have hd := g.width.1
  refine ⟨min (d*r) (u*r/2),by positivity,fun v hv => ?_⟩
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv.2
  refine ⟨hv₁,?_⟩
  have ht : Tendsto (fun L : ℝ => L*r) atTop atTop := tendsto_id.atTop_mul_const hr
  filter_upwards [ht.eventually h,eventually_gt_atTop (0:ℝ)] with L hL hp
  have hs := placed g hp
  have hm : 2*(L*v) ≤ u*(L*r) := by linarith only [mul_lt_mul_of_pos_left hv₂ hp]
  have hw := retain_window g.base v
  rw [read_eq _ hp g.base g.first g.last,read_eq _ hp hw g.first g.last,
    read_eq _ hp hw (g.first.union g.last) (g.base.sdiff hw),
    scale_diff hp,scale_union,retain_scale hp]
  exact charge_closed (Plane.strip hν).submod hs (mul_pos hp hv.1) (hL hs hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
