module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Multiplier
import Mathlib.Tactic.Linarith

/-! The two supports can be placed in one oriented chart with uniformly
small errors in both the slopes and their radial increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}

open scoped Topology

namespace Input


theorem deliver :
    ∃ E ≥ (1:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in (basis C D),
      ∃ Q t v m n, View E i.θ i.a ε i.g i.b i.c i.F Q t v m n ∧ Exact E i.θ i.a i.g i.b i.c Q t v m n := by
  classical
  obtain ⟨E,hE,hm⟩ := motion (C := C) (D := D)
  obtain ⟨A,_,hA⟩ := measured (other_pos_change 2 (rise_close (C := C) (D := D))).left other_pos
  obtain ⟨B,_,hB⟩ := measured (rise_close (C := C) (D := D)).left rise_pos.sqrt
  let M := max E (max A B)
  have h₁ : E ≤ M := le_max_left ..
  have h₂ : A ≤ M := le_max_of_le_right (le_max_left ..)
  have h₃ : B ≤ M := le_max_of_le_right (le_max_right ..)
  refine ⟨M,hE.trans h₁,fun ε he => ?_⟩
  have hl := tariffs (C := C) (D := D) (V := other)
    (other_pos_change 0 depth_close) (other_pos_change 1 shift_close)
    (other_pos_change 2 rise_close) other_pos he
  have hr := tariffs (C := C) (D := D) (V := target)
    depth_close shift_close rise_close rise_pos.sqrt he
  filter_upwards [hm,hl,hr,short_event,normal_pos.event,rise_pos.event,other_pos.event,hA,hB]
    with i hi ha hb hc hn hy ho hK hJ
  have hh (r : ℝ) : ∃ Q : Rigid, r ∈ widths →
      (∀ x y, Q (skew x y) = skew (Q x) (Q y)) ∧
      Q (i.mark r) = place i.a ∧ Q (i.spindle r) = i.target r ∧
      ∀ x : Space, Q x = i.convert r x := by
    by_cases h : r ∈ widths
    · obtain ⟨Q,hq⟩ := i.configured h hc (hn r h) (hy r h)
      exact ⟨Q,fun _ => hq⟩
    exact ⟨LinearIsometryEquiv.refl ℝ Space,fun w => (h w).elim⟩
  choose Q hQ using hh
  refine ⟨Q,(fun r => coeff (i.other r)),(fun r => coeff (i.target r)),
    (fun r => tilt (i.other r)),(fun r => tilt (i.target r)),
    ⟨fun r h => (hQ r h).1,fun r h => (hQ r h).2.1,?_,?_,ha.1,hb.1,ha.2,hb.2,?_⟩,
    ⟨fun r => i.other r 2,(hK M h₂).1,(hK M h₂).2,?_⟩,
    ⟨i.rise,(hJ M h₃).1,(hJ M h₃).2,?_⟩⟩
  · intro r h
    have k := hQ r h
    exact read_left h k.2.1 (other_image h k.2.2.1 k.2.2.2) (ho r h)
  · intro r h
    exact read_right h hc (hQ r h).2.2.1 (Real.sqrt_pos.mpr (hy r h))
  · intro r h t ht x
    exact (hi Q (fun u hu => (hQ u hu).2.2.2) r h t ht x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)) (norm_nonneg _))
  · intro r h
    have k := hQ r h
    have hl' := other_image h k.2.2.1 k.2.2.2
    exact measure h hl' (ho r h) (measure_left h k.2.1 hl')
  intro r h
  exact measure (i := i) (x := i.c) h (hQ r h).2.2.1
    (Real.sqrt_pos.mpr (hy r h)) (i.measure_right r hc)

end Input

theorem exact_offer (_hC : 1 ≤ C) (_hD : 1 ≤ D) :
    ∃ E ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (1/10^6), ExactOffer C D ε δ E := by
  obtain ⟨E,hE,h⟩ := Input.deliver (C := C) (D := D)
  refine ⟨E,hE,fun ε he => ?_⟩
  obtain ⟨S,hS,hi⟩ := mem_comap.mp (h ε he)
  obtain ⟨δ,hδ,hδ'⟩ := (show (S ∩ Ioc (0:ℝ) (1/10^6)).Nonempty from
    Filter.nonempty_of_mem (inter_mem hS (Ioc_mem_nhdsGT (by norm_num))))
  refine ⟨δ,hδ',?_⟩
  intro θ ht β X Y g hs hw hr u hu a ha b c F hb hc hf
  let i : Input C D := ⟨θ,β,X,Y,g,δ,u,a,b,c,F,ht,hs,hw,hr,⟨hδ'.1,hδ'.2.trans (by norm_num)⟩,hu,ha,hb,hc,hf⟩
  exact hi (a := i) hδ

theorem offer (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ E ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, Offer C D ε δ E := by
  obtain ⟨E,hE,h⟩ := exact_offer hC hD
  refine ⟨E,hE,fun ε he => ?_⟩
  obtain ⟨δ,hδ,k⟩ := h ε he
  refine ⟨δ,⟨hδ.1,hδ.2.trans (by norm_num)⟩,?_⟩
  intro θ ht β X Y g hs hw hr u hu a ha b c F hb hc hf
  obtain ⟨Q,t,v,m,n,hq,_⟩ := k θ ht hs hw hr u hu a ha hb hc hf
  exact ⟨Q,t,v,m,n,hq⟩

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
