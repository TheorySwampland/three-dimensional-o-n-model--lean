module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Slit.Port
import Mathlib.Tactic.Linarith

/-! Cut the buffer using a small symmetric interval of ramp heights.
Only points close to the endpoints can see past a vertical wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

open Rim Rim.Slit

variable {s R W a b q d : ℝ} {A C T : Set ℂ}

private theorem escape {x y : ℂ} (h : Ramp s R W a b A C T)
    (hd : 0 < d) (hu : d < s/1000000) (he : d = gap q s/1000)
    (hx : x ∈ C) (hf : |face s a b x| ≤ d) (hy : y ∉ C) (hn : ‖x-y‖ < d) :
    ‖x-⟨0,a⟩‖ < gap q s ∨ ‖x-⟨W,b⟩‖ < gap q s := by
  have hl := (abs_le.mp hf).1
  have hr := (abs_le.mp hf).2
  have hc := close_of_norm hn
  have ht : |face s a b y| ≤ s/8 := by
    have hh := (face_close (s := s) (a := a) (b := b) hc)
    have hs := abs_sub_le (face s a b y) (face s a b x) 0
    rw [sub_zero,sub_zero,abs_sub_comm (face s a b y)] at hs
    linarith only [hf,hh,hu,hd,hs]
  have hw := h.walls x (.inr hx)
  by_cases h₁ : 0 < y.re
  · have h₂ : W ≤ y.re := le_of_not_gt fun hw' => hy (h.core y h₁ hw' ht)
    have h₃ : W-d ≤ x.re := by linarith only [h₂,(abs_lt.mp hc.1).1]
    have hz : d < x.re-s := by linarith only [h₃,h.width,hu,hd]
    have him : x.im-b ≤ d := (min_le_iff.mp hr).resolve_right
      (not_le.mpr (hz.trans_le (le_max_left _ _)))
    exact .inr (caught hd he (abs_le.mpr (by constructor <;> linarith only [hw.2,hd,h₃]))
      (abs_le.mpr (by constructor <;> linarith only [him,hd,hl.trans (min_le_left ..)])))
  have h₃ : x.re < d := by linarith only [h₁,(abs_lt.mp hc.1).2]
  have hz : x.re-s < -d := by linarith only [h₃,hu,hd]
  have him : -d ≤ x.im-a :=
    (le_max_iff.mp (hl.trans (min_le_right ..))).resolve_left hz.not_ge
  have hie : x.im-a ≤ face s a b x :=
    le_min (sub_le_sub_left h.drop _) (le_max_right ..)
  exact .inl (caught hd he (abs_le.mpr (by constructor <;> linarith only [hw.1,hd,h₃]))
    (abs_le.mpr (by constructor <;> linarith only [him,hie,hr,hd])))

theorem Ramp.slit (h : Ramp s R W a b A C T) (hq : 0 < q) (hu : q ≤ 1/8000) :
    Nonempty (SlitWide q s R A C T) := by
  let d := gap q s/1000
  obtain ⟨hd,hsmall⟩ := cover_gap hq hu h.pos
  change 0 < d at hd
  change d < s/1000000 at hsmall
  have hu' : d ≤ s/8 := by linarith only [hsmall,h.pos]
  let P := west s A C T 0 a h.left_chart
  let Q := east s A C T W b h.right_chart
  let S := {x ∈ C | |face s a b x| ≤ d}
  let K := {x ∈ C | d < face s a b x}
  have hs : 6*ρ*s ≤ ‖P.p-Q.p‖ := by
    refine separated _ _ ?_
    change 6*ρ*s ≤ W-0
    unfold ρ
    linarith only [h.pos,h.width]
  have hk : K ⊆ C \ S := fun _ hx => ⟨hx.1,fun hw =>
    hx.2.not_ge ((le_abs_self _).trans hw.2)⟩
  have ht : Disjoint A T := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have he := h.clear x (.inl hx) (by linarith only [h.high x hx,h.pos]) x hy
    rw [sub_self,norm_zero] at he
    linarith only [he,h.pos]
  refine ⟨⟨S,K,0,P,Q,hs,fun _ hx => hx.1,hk,ht,h.ac,h.tc,?_,?_,?_,?_⟩⟩
  · intro x hx
    rw [sub_zero]
    exact h.extent x (hx.elim (fun ha => ha.elim Or.inl (fun hk => .inr hk.1))
      (fun hw => .inr hw.1))
  · intro x hx y hy
    have hh : d ≤ face s a b x := hx.elim (fun ha => hu'.trans (h.high _ ha)) (fun hk => hk.2.le)
    rcases hy with hT|hC
    · have hmem : x ∈ A ∪ C := hx.elim Or.inl (fun hk => .inr hk.1)
      exact hu'.trans (h.clear x hmem (by linarith only [hh,hd,hu']) y hT)
    have hc : face s a b y < -d := lt_of_not_ge fun hl =>
      hC.1.2 ⟨hC.1.1,abs_le.mpr ⟨hl,le_of_not_gt (fun hj => hC.2 ⟨hC.1.1,hj⟩)⟩⟩
    refine le_of_not_gt fun hn => ?_
    change ‖x-y‖ < d at hn
    have hl := face_close (s := s) (a := a) (b := b) (close_of_norm hn)
    linarith only [hh,hc,hd,(abs_lt.mp hl).2]
  · intro x hx y hy
    rcases hy with ha|ht'
    · refine le_of_not_gt fun hn => ?_
      have hl := face_close (s := s) (a := a) (b := b) (close_of_norm hn)
      change |face s a b x - face s a b y| < d at hl
      linarith only [h.high y ha,(abs_le.mp hx.2).2,(abs_lt.mp hl).1,hsmall,h.pos]
    exact hu'.trans (h.clear x (.inr hx.1) ((neg_le_neg hu').trans (abs_le.mp hx.2).1) y ht')
  intro x hx hl hr y hy
  exact le_of_not_gt fun hn => (escape h hd hsmall rfl hx.1 hx.2
    (fun hc => hy (.inr hc)) hn).elim hl.not_gt hr.not_gt
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
