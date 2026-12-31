module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Sight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Enlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A station records the two fixed portions of a raised graph and
the position of the observation. It supplies the two readings with
opposite normals at the same point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Real Metric Biarc
open Strong.Hinge (arc Paid)
open scoped RealInnerProductSpace

variable {r t d s w b l g u : ℝ} {f : Frame} {p : Patch} {Y : Set Space}

theorem Support.Visible.widen {a : Support} (h : a.Visible f r)
    (ht : r ≤ t) (hu : t ≤ 1/10^22) : a.Visible f t :=
  ⟨⟨h.scale.1.trans_le ht,hu⟩,h.direction,h.bound,h.tilt,
    h.offset.trans (by linarith only [ht]),h.round⟩

theorem Sight.widen {a b : Support} (h : Sight f a b Y r d s w) (ht : r ≤ t) :
    Sight f a b Y t d s w :=
  ⟨h.width,h.small.trans ht,h.angle,
    fun y hy => (h.near y hy).trans_le (by linarith only [ht]),
    h.far,h.right,h.space,h.floor,h.roof⟩

def Patch.agrees (p : Patch) (a : Support) (y : Space) :=
  (y ∈ p.below ↔ y ∈ a.lower) ∧ (y ∈ p.above ↔ y ∈ a.reverse.lower)

structure Station (p : Patch) (f : Frame) (Y : Set Space) (r d s w b : ℝ) : Prop where
  anchor : -(3/4:ℝ) ≤ f.base 0
  short : 2*r ≤ 1/10^22
  region : p.Visible f r
  test : Sight f p.floor p.roof Y r d s w
  chip : s ∈ Ioc 0 r
  curvature : |b| ≤ 11
  curved : b ≠ 0
  start : ∀ y : Space, ‖y‖ = 1 → ‖y-f.base‖ < 2*s → p.agrees (Support.based f b) y
  finish : ∀ y : Space, ‖y‖ = 1 → ‖y-f.base‖ < 2*r → r/2 < ⟪f.tangent,y⟫ →
    p.agrees p.floor y

theorem side_forward (f : Frame) (hr : r ∈ Ioc (0:ℝ) (1/10^22)) (ht : t ∈ Icc r (2*r))
    {z : ℂ} (hz : z ∈ sides t (t/10000) (-1)) :
    ‖chart f z-f.base‖ < 2*r ∧ r/2 < ⟪f.tangent,chart f z⟫ := by
  have hh := mem_ball_zero_iff.mp (end_small (hr.1.trans_le ht.1) hz)
  refine ⟨(chart_close _ _).trans_lt (hh.trans_le ht.2),?_⟩
  rw [chart_tangent,stereo_one,lt_div_iff₀ (by positivity)]
  have hn : ‖z‖ ≤ 1 := by linarith only [hh,ht.2,hr.2]
  linarith only [hz.1.2,ht.1,hr.1,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) hr.1.le]

namespace Station

variable (h : Station p f Y r d s w b)
include h

theorem visible (ht : t ∈ Icc r (2*r)) : p.Visible f t :=
  ⟨h.region.floor.widen ht.1 (ht.2.trans h.short),
    h.region.roof.widen ht.1 (ht.2.trans h.short),
    h.region.left.widen ht.1 (ht.2.trans h.short),
    h.region.right.widen ht.1 (ht.2.trans h.short)⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

theorem direct (m : Seamless M) (hl : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s) (hp : Paid x M (s/2) (4*g) (-b) u)
    (ht : t ∈ Icc r (2*r)) : Pilot x M f p.below Y t l s g b d u := by
  have a := h.visible ht
  have k := h.test.widen ht.1
  refine a.direct.pilot a.good m h.anchor (h.test.observe (by linarith only [h.short]))
    hl ⟨h.chip.1,h.chip.2.trans ht.1⟩ hg hg' h.curvature h.curved ?_ ?_
    ⟨h.test.angle,hd⟩ h.test.away (k.band a.floor a.roof
      (fun _ hy => .inl hy.1) (fun _ hy => hy.imp id And.left)) hp
  · ext z
    rw [mem_inter_iff,mem_inter_iff]
    refine and_congr_left fun hz => ?_
    exact (h.start _ (chart_unit f z) ((chart_close f z).trans_lt
      (mem_ball_zero_iff.mp hz))).1.trans (Support.based_score f b z)
  refine ⟨0,?_⟩
  change (chart f ⁻¹' p.below) ∩ _ = (p.floor.curve f).lower ∩ _
  rw [← a.floor.lower]
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  refine and_congr_left fun hz => ?_
  obtain ⟨h₁,h₂⟩ := side_forward f h.region.floor.scale ht hz
  exact (h.finish _ (chart_unit f z) h₁ h₂).1

theorem inverse (m : Seamless M) (hl : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s) (hp : Paid x M (s/2) (4*g) b u)
    (ht : t ∈ Icc r (2*r)) : Pilot x M (opposite f) p.above Y t l s g (-b) d u := by
  have a := h.visible ht
  have k := h.test.reverse.widen ht.1
  refine a.inverse.pilot a.good_inverted m h.anchor
    (h.test.reverse.observe (by linarith only [h.short]))
    hl ⟨h.chip.1,h.chip.2.trans ht.1⟩ hg hg' (by rw [abs_neg]; exact h.curvature)
    (neg_ne_zero.mpr h.curved) ?_ ?_ ⟨h.test.angle,hd⟩ h.test.reverse.away
    (k.band a.floor.opposite a.roof.opposite
      (fun _ hy => ⟨hy.1,.inl hy.2⟩) (fun _ hy => .inl hy.1)) (by rwa [neg_neg])
  · ext z
    rw [mem_inter_iff,mem_inter_iff]
    refine and_congr_left fun hz => ?_
    have hh := (h.start _ (chart_unit (opposite f) z) ((chart_close (opposite f) z).trans_lt
      (mem_ball_zero_iff.mp hz))).2
    rw [reverse_based] at hh
    exact hh.trans (Support.based_score _ _ _)
  refine ⟨0,?_⟩
  change (chart (opposite f) ⁻¹' p.above) ∩ _ =
    (p.floor.reverse.curve (opposite f)).lower ∩ _
  rw [← a.floor.opposite.lower]
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  refine and_congr_left fun hz => ?_
  obtain ⟨h₁,h₂⟩ := side_forward (opposite f) h.region.floor.scale ht hz
  rw [opposite_tangent] at h₂
  exact (h.finish _ (chart_unit (opposite f) z) h₁ h₂).2

end Station

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
