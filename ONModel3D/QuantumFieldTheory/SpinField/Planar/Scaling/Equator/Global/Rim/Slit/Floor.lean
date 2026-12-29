module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Roof

/-! # Where the horizontal leg meets a fixed wall

Throughout a small horizontal strip the roof and the bottom have
strict slack. On this strip only the two side walls can lead out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ u v t d : ℝ} {x y z : ℂ} {A C T : Set ℂ}

structure Floor (H s b : ℝ) : Prop where
  pos : 0 < s
  height : s/15 ≤ H
  lower : -s/16 ≤ b
  upper : b ≤ -s/32

namespace Floor

variable {b : ℝ} (h : Floor H s b)

include h

theorem strip (z : ℂ) (hz : |z.im-b| < 4*ρ*s) (hx : z.re ≤ 7*s/2) :
    (z ∈ panel W H v ↔ 0 < z.re ∧ z.re < W) ∧ z ∉ slice W H u v := by
  unfold ρ at hz
  have hi : -H < z.im := by linarith only [h.height,h.lower,h.pos,(abs_lt.mp hz).1]
  have hu : z.im < -(1/128)*z.re := by
    linarith only [hx,h.upper,h.pos,(abs_lt.mp hz).2]
  exact ⟨⟨fun ht => ⟨(panel_low ht).1,(panel_low ht).2.1⟩,
    fun hh => .inl ⟨hh.1,hh.2,hi,hu⟩⟩,fun hm => hu.not_ge (slice_bounds hm).2.2.2.2.1⟩

theorem exit (hd : d < s/1000000) (hx : x.re ≤ 3*s + d) (hh : |x.im-b| ≤ d)
    (hy : y ∉ panel W H v) (hc : Close d x y) : y.re ≤ 0 ∨ W ≤ y.re := by
  have h₁ := abs_lt.mp hc.1
  have h₂ := abs_lt.mp hc.2
  have hi : |y.im-b| < 4*ρ*s := by
    unfold ρ
    exact abs_lt.mpr ⟨by linarith only [h₂.2,(abs_le.mp hh).1,hd,h.pos],
      by linarith only [h₂.1,(abs_le.mp hh).2,hd,h.pos]⟩
  have hr : y.re ≤ 7*s/2 := by linarith only [h₁.1,hx,hd,h.pos]
  exact not_and_or.mp (fun hm => hy ((h.strip (u := v) y hi hr).1.mpr hm)) |>.imp le_of_not_gt le_of_not_gt

theorem east_end (r q : ℝ) (hw : s = W) (z : ℂ) (hz : Close (2*ρ*s) z ⟨W,b⟩) :
    (z ∈ panel W H v ↔ z.re < W) ∧ z ∉ slice W H u v ∪ far r q := by
  have hx : |z.re-W| < 2*ρ*s := hz.1
  have hy : |z.im-b| < 2*ρ*s := hz.2
  unfold ρ at hx hy
  have h₀ : 0 < z.re := by linarith only [hw,h.pos,(abs_lt.mp hx).1]
  have ht := h.strip (u := u) (v := v) (W := W) z
    (hy.trans_le (by unfold ρ; linarith only [h.pos]))
    (by linarith only [hw,h.pos,(abs_lt.mp hx).2])
  exact ⟨ht.1.trans (and_iff_right h₀),fun hz => hz.elim ht.2 fun h' => h'.2.1.not_ge h₀.le⟩

theorem west_end (hW : s ≤ W) (hg : 8*s ≤ q^2*r) (z : ℂ)
    (hz : Close (2*ρ*s) z ⟨0,b⟩) :
    (z ∈ panel W H v ↔ 0 < z.re) ∧ z ∉ slice W H u v ∪ far r q := by
  have hx : |z.re-0| < 2*ρ*s := hz.1
  have hy : |z.im-b| < 2*ρ*s := hz.2
  unfold ρ at hx hy
  rw [sub_zero] at hx
  have h₁ : z.re < W := by linarith only [hW,h.pos,(abs_lt.mp hx).2]
  have ht := h.strip (u := u) (v := v) (W := W) z
    (hy.trans_le (by unfold ρ; linarith only [h.pos]))
    (by linarith only [h.pos,(abs_lt.mp hx).2])
  refine ⟨ht.1.trans (and_iff_left h₁),fun hz => hz.elim ht.2 ?_⟩
  intro hf
  have h₂ : |z.im| < 8*s := abs_lt.mpr
    ⟨by linarith only [h.lower,h.pos,(abs_lt.mp hy).1],
      by linarith only [h.upper,h.pos,(abs_lt.mp hy).2]⟩
  exact hf.2.2.2.2.elim (fun he => by linarith only [hx,hg,h.pos,he])
    (fun he => h₂.not_ge (hg.trans he))

end Floor

theorem inside_slice {l w b : ℝ} (hs : 0 < s) (hd : d < s/1000000)
    (hu : l + s/8 ≤ u) (hv : v + s/8 ≤ w) (hv' : v ≤ 2*s) (hb : b ≤ -s/32)
    (hx : x ∈ slice W H u v) : (Reach.mk l w b).face (3*d) x ∧ Small s x := by
  obtain ⟨h₁,_,h₂,h₃,h₄,h₅⟩ := slice_bounds hx
  constructor
  · exact ⟨by dsimp; linarith only [h₂,hu,hs,hd],
      by dsimp; linarith only [h₃,hv,hs,hd],
      by dsimp; linarith only [h₄,h₃,hv',hs,hd,hb]⟩
  exact ⟨by rw [abs_of_pos h₁]; linarith only [h₃,hv',hs],
    abs_le.mpr ⟨by linarith only [h₄,h₃,hv',hs],by linarith only [h₅,h₃,hv',hs]⟩⟩

theorem inside_panel {l w b : ℝ} (hs : 0 < s) (hd : d < s/1000000)
    (hw : w ≤ 3*s) (hb : -s/16 ≤ b) (hx : x ∈ panel W H v)
    (hf : (Reach.mk l w b).face (-d) x) : Small s x := by
  have h := panel_low hx
  have hr : x.re < w+d := by
    have hh : x.re < w-(-d) := hf.2.1
    rwa [sub_neg_eq_add] at hh
  have hu : b + -d < x.im := hf.2.2
  exact ⟨by rw [abs_of_pos h.1]; linarith only [hr,hw,hs,hd],
    abs_le.mpr ⟨by linarith only [hu,hb,hs,hd],by linarith only [h.2.2.2,hr,hw,hs,hd]⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
