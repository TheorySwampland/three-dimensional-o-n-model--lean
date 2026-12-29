module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Floor
import Mathlib.Tactic.Linarith

/-! A step in the slit stays below the shoulder while the remaining graph moves vertically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Arm.Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {f : ℝ → ℝ} {X A : Set ℂ}
    {s ε L q W D : ℝ}

def outer (L t y : ℝ) : Set ℂ :=
  {z | -(2*L) < z.re ∧ z.re ≤ 0 ∧ |z.im| < 4*L ∧ (t ≤ |z.re| ∨ t ≤ |z.im-y|)}

theorem window_outer (L t y : ℝ) : Sweep.Window (outer L t y) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
    ((isOpen_lt Complex.continuous_im.abs continuous_const).measurableSet.inter
    ((isClosed_le continuous_const Complex.continuous_re.abs).measurableSet.union
    (isClosed_le continuous_const (Complex.continuous_im.sub continuous_const).abs).measurableSet))),
    ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨2*L+4*L,?_⟩
  rintro z ⟨hx,hw,hh,_⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (by rw [abs_of_nonpos hw]; linarith only [hx]) hh.le)

structure Corridor (s L q W ε : ℝ) (f : ℝ → ℝ) (X : Set ℂ)
    : Prop extends Track L q W f X where
  margin : 0 < s
  short : 8*s ≤ ε*L
  small : ε ≤ 1/8
  mesh : 4*q ≤ ε/200
  span : 4*s ≤ W
  height : |f 0| ≤ L
  near : ∀ x ∈ Icc (0:ℝ) (2*s), |f x-f 0| ≤ ε*L/8

namespace Corridor

variable (h : Corridor s L q W ε f X)
include h

theorem step : 0 < ε := by linarith only [h.thick,h.mesh]

theorem scale : 0 < ε*L := mul_pos h.step h.pos

theorem small_step : ε*L ≤ L/8 :=
  (mul_le_mul_of_nonneg_right h.small h.pos.le).trans_eq (by ring)

theorem step_le : q*L ≤ ε*L/800 := by
  linarith only [mul_le_mul_of_nonneg_right h.mesh h.pos.le]

theorem clearance (ha : Cut f A) :
    WallClear s L W (ε*L) (f 0)
      (swept W (-(3*L)) L A (2*q) \ swept W (-(3*L)) L A (-(ε/200)-2*q))
      (swept W (-(3*L)) L A (-(ε/200)-2*q)) (outer L (ε*L) (f 0)) := by
  let B := swept W (-(3*L)) L A (2*q)
  let C := swept W (-(3*L)) L A (-(ε/200)-2*q)
  have hc : C ⊆ B := ha.mono h.pos W _ (by linarith only [h.thick,h.step])
  have hl (z : ℂ) (hz : z ∈ B \ C) :
      f z.re + (-(ε/200)-2*q)*L ≤ z.im :=
    le_of_not_gt fun hu => hz.2 ⟨hz.1.1,hz.1.2.1,hz.1.2.2.1,(ha.shifted _).below z hu⟩
  have hv (z : ℂ) (hz : z ∈ B \ C ∪ C) : z ∈ B :=
    hz.elim (fun h' => h'.1) (fun h' => hc h')
  refine ⟨h.margin,h.short,h.small_step,h.span,h.width,h.height,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hw := hv z hz
    have hg := (ha.shifted _).above z hw.2.2.2
    exact ⟨hw.1,hw.2.1,abs_le.mpr
      ⟨by linarith only [hw.2.2.1,h.pos],by linarith only [hg,h.cap z.re,
        h.step_le,h.small_step,h.pos]⟩⟩
  · intro z hz
    linarith only [hl z hz,(abs_le.mp (h.bound z.re)).1,h.step_le,h.small_step,h.pos]
  · intro z hz ht
    have hw := hv z hz
    have hg := (ha.shifted _).above z hw.2.2.2
    linarith only [hg,(abs_le.mp (h.near z.re ⟨hw.1.le,ht⟩)).2,h.step_le,h.scale]
  · intro z hz ht
    linarith only [hl z hz,(abs_le.mp (h.near z.re ⟨hz.1.1.le,ht⟩)).1,h.step_le,h.scale]
  · intro z hx hw hi hu
    refine ⟨hx,hw,by linarith only [hi,h.pos],(ha.shifted _).below z ?_⟩
    rcases hu with hu | ⟨ht,hu⟩
    · linarith only [hu,(abs_le.mp (h.bound z.re)).1,h.step_le,h.small_step,h.pos]
    linarith only [hu,(abs_le.mp (h.near z.re ⟨hx.le,ht⟩)).1,h.step_le,h.scale]
  · exact fun _ hz => ⟨hz.2.1,hz.2.2.2⟩
  · exact disjoint_left.mpr fun _ hz hm => hz.2 hm
  exact disjoint_left.mpr fun _ hz hm => hz.2.1.not_gt hm.1

def cost (S : Finset Sweep.Site → ℝ) (W L ε : ℝ) (A : Set ℂ) (y : ℝ) :=
  reading S W (-(3*L)) L A (outer L (ε*L) y)

theorem mono (hs : Submodular S) (ha : Cut f A) :
    Monotone (cost S W L ε A (f 0)) :=
  ha.read_mono h.cap hs h.pos (window_outer ..)
    (fun _ hz hx => False.elim (hz.2.1.not_gt hx))

theorem budget (hd : Allowance S D) (ha : Cut f A) :
    cost S W L ε A (f 0) (2*q) - cost S W L ε A (f 0) (-(ε/200)-2*q) ≤ D*(L/s)^2 := by
  unfold cost
  rw [ha.read_sub h.cap S h.pos _ _ (window_outer ..) (by linarith only [h.step,h.thick])]
  exact hd (by linarith only [h.short,h.small_step,h.pos]) ((ha.sweep h.cap ..).sdiff
    (ha.sweep h.cap ..)) (ha.sweep h.cap ..) (window_outer ..) (h.clearance ha).ramp

end Corridor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
