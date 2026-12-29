module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Through
import Mathlib.Tactic.Linarith

/-! Fill the new column except for one short piece, then reverse the
reading at that piece. Its new condition is the actual cut on the patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Arm.Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {f : ℝ → ℝ} {X A : Set ℂ}
    {s ε L q W V D b l r t τ K C α : ℝ} {m : Form}

def under (l r b : ℝ) (A : Set ℂ) : Set ℂ :=
  {z | l < z.re ∧ z.re < r ∧ b < z.im ∧ z ∈ A}

theorem Cut.under (h : Cut f A) (hj : ∀ x, f x ≤ D) (l r b : ℝ) :
    Sweep.Window (Shoulder.under l r b A) := by
  refine ⟨(isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
    ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
    ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    h.measurable)),?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨max (-l) r+max (-b) D,?_⟩
  rintro z ⟨hx,hw,hb,ha⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (abs_le.mpr ⟨(neg_le.mpr (le_max_left ..)).trans hx.le,
      hw.le.trans (le_max_right ..)⟩) (abs_le.mpr ⟨(neg_le.mpr (le_max_left ..)).trans hb.le,
       ((h.above z ha).trans (hj _)).trans (le_max_right ..)⟩))

def TipAt (S : Finset Sweep.Site → ℝ) (m : Form) (K τ C α ε : ℝ) : Prop :=
  ∀ {x L : ℝ} {f : ℝ → ℝ} {A X : Set ℂ}, 0 < L →
    Regular m K L (τ*L) f x → Cut f A → Sweep.Window X →
    X ⊆ box ⟨x,f x⟩ (2*ε*L) (2*ε*L) →
      fee S (box ⟨x,f x⟩ (τ*L) (τ*L)) X A ≤ C*ε^α

structure Wall (m : Form) (K τ s L q W V ε : ℝ) (f : ℝ → ℝ) (X : Set ℂ)
    : Prop extends Corridor s L q W ε f X where
  far : ∀ z ∈ X, τ*L ≤ z.re
  ratio : τ ≤ 1/32
  thin_tip : 2*ε ≤ τ
  old : τ*L ≤ W
  reach : τ*L ≤ V
  short_wall : V ≤ L
  line : Regular m K L (τ*L) f 0

namespace Wall

variable (h : Wall m K τ s L q W V ε f X)
include h

set_option maxHeartbeats 450000 in
theorem move (hs : Submodular S) (he : ExteriorMonotone S)
    (hp : TipAt S m K τ C α ε) (ha : Cut f A) (ht : t ∈ Icc (-(ε/200)) 0) :
    gain S (shift (t*L) X) (swept W (-(3*L)) L A t) -
    gain S (shift (t*L) X) (under (-V) W (-(3*L)) (shift (t*L) A)) ≤
    Corridor.cost S W L ε A (f 0) (t+2*q) -
      Corridor.cost S W L ε A (f 0) (t-2*q) + C*ε^α := by
  let E := shift (t*L) X
  let H := swept W (-(3*L)) L A t
  let H' := under (-V) W (-(3*L)) (shift (t*L) A)
  let Y := H' \ H
  let O := box ⟨0,f 0⟩ (ε*L) (ε*L)
  let Z := Y ∩ O
  let U := Y \ O
  let P := box ⟨0,f 0+t*L⟩ (τ*L) (τ*L)
  have hew : Sweep.Window E := window_shift h.window _
  have hw : Sweep.Window H := ha.sweep h.cap ..
  have hw' : Sweep.Window H' := (ha.shifted _).under
    (D := 9*L/8 + t*L) (fun x => add_le_add (h.cap x) le_rfl) ..
  have hu : Sweep.Window U := (hw'.sdiff hw).sdiff (window_box ..)
  have hz : Sweep.Window Z := (hw'.sdiff hw).inter (window_box ..)
  have ht₁ := mul_le_mul_of_nonneg_right ht.1 h.pos.le
  have ht₂ := mul_nonpos_of_nonpos_of_nonneg ht.2 h.pos.le
  have ht₃ := mul_le_mul_of_nonneg_right h.ratio h.pos.le
  have ht₄ := mul_le_mul_of_nonneg_right h.thin_tip h.pos.le
  have hm : H ⊆ H' := by
    intro z h'
    exact ⟨by linarith only [h.reach,h.scale,ht₄,h'.1],h'.2⟩
  have hy (z : ℂ) (h' : z ∈ Y) : z.re ≤ 0 :=
    le_of_not_gt fun hh => h'.2 ⟨hh,h'.1.2⟩
  have hx (z : ℂ) (h' : z ∈ E) : τ*L ≤ z.re := by
    simpa only [Complex.sub_re,sub_zero] using h.far (z-⟨0,t*L⟩) h'
  have hxy : Disjoint E Y := disjoint_left.mpr fun z hg hd =>
    (hy z hd).not_gt (lt_of_lt_of_le (by linarith only [ht₄,h.scale]) (hx z hg))

  have hf (z : ℂ) (h' : z ∈ U) : z ∈ outer L (ε*L) (f 0) := by
    have hg := (ha.shifted _).above z h'.1.1.2.2.2
    refine ⟨by linarith only [h'.1.1.1,h.short_wall,h.pos],hy z h'.1,
      abs_lt.mpr ⟨by linarith only [h'.1.1.2.2.1,h.pos],
        by linarith only [hg,h.cap z.re,ht₂,h.pos]⟩,?_⟩
    by_cases h'' : ε*L ≤ |z.re|
    · exact Or.inl h''
    exact Or.inr (le_of_not_gt fun hg' => h'.2 ⟨by simpa using lt_of_not_ge h'',hg'⟩)
  have hr (z : ℂ) (hp' : z ∈ P) :
      -V < z.re ∧ z.re < W ∧ -(3*L) < z.im ∧ z ∉ E := by
    have hm' : |z.re| < τ*L := by simpa using hp'.1
    have ht' : -(τ*L) < z.im - (f 0+t*L) := (abs_lt.mp hp'.2).1
    have hu' := (abs_lt.mp hm').2
    refine ⟨by linarith only [h.reach,(abs_lt.mp hm').1],hu'.trans_le h.old,?_,
      fun he' => hu'.not_ge (hx z he')⟩
    linarith only [ht₁,ht₃,ht',h.small_step,(abs_le.mp h.height).1,h.pos]
  have hei : Z ⊆ box ⟨0,f 0+t*L⟩ (2*ε*L) (2*ε*L) := by
    intro z h'
    refine ⟨h'.2.1.trans_le (by linarith only [h.scale]),abs_lt.mpr ?_⟩
    have hv : |z.im - f 0| < ε*L := h'.2.2
    change -(2*ε*L) < z.im - (f 0+t*L) ∧ z.im - (f 0+t*L) < 2*ε*L
    constructor <;> linarith only [ht₁,ht₂,h.scale,(abs_lt.mp hv).1,(abs_lt.mp hv).2]
  have hm' : ∀ z ∈ P, z ∈ shift (t*L) A ↔ z ∈ H' := by
    intro z hz'
    obtain ⟨hv,hw'',hi,_⟩ := hr z hz'
    exact ⟨fun hb => ⟨hv,hw'',hi,hb⟩,fun hb => hb.2.2.2⟩
  have hgo := through hs he hew hw hw' (show Sweep.Window O from window_box ..)
    (show Sweep.Window P from window_box ..) (ha.shifted (t*L)).measurable hm hxy
    (disjoint_left.mpr fun z h' => (hr z h').2.2.2) hm'
  have hzfee := hp (x := 0) (L := L) h.pos (h.line.plus (t*L)) (ha.shifted (t*L)) hz hei
  refine hgo.trans (add_le_add ?_ hzfee)
  exact h.bracket (t := t) (W := W) (b := -(3*L)) hs ha (by linarith only [h.pos]) (abs_le.mpr
    ⟨by linarith only [ht.1,h.small],by linarith only [ht.2]⟩) hu
    (window_outer L (ε*L) (f 0)) hf (fun _ h' hh => False.elim (h'.2.1.not_gt hh))

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
