module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Wall

/-! # The final cut inside the omitted square at the apex -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ : ℝ}

theorem last (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1/8000) (hr : 0 < r)
    (hq : 0 < q) (hu : q ≤ 1/8000) (hW : r ≤ W) (_hw : W ≤ 5*r) (hH : r/3 ≤ H) (_hh : H ≤ r)
    (hs : 0 < s) (hs' : s ≤ q^2*r/8) :
    Nonempty (SlitData q₀ s (panel W H 0 \ panel W H s) (panel W H s) (far r q)) := by
  have hq' : q^2 ≤ 1 := pow_le_one₀ hq.le (by linarith only [hu])
  have hg : 8*s ≤ q^2*r := by linarith only [hs']
  have hh : 8*s ≤ r := hg.trans (mul_le_of_le_one_left hr.le hq')
  have hi : s/15 ≤ H := by linarith only [hh,hH,hr]
  have ht : Ridge W H 0 s s (2*s) (1/128) :=
    ⟨hs,hi,hs.le,by linarith,by linarith,by linarith,.inr ⟨by linarith,rfl⟩⟩
  have hb : Floor H s (-s/16) := ⟨hs,hi,le_rfl,by linarith⟩
  let R : Reach := ⟨-s,2*s,-s/16⟩
  let d := gap q₀ s/1000
  have hd : 0 < d := (cover_gap hq₀ hq₁ hs).1
  have hd' : d < s/1000000 := (cover_gap hq₀ hq₁ hs).2
  let L := west s (slice W H 0 s) (panel W H s) (far r q) 0 (-s/16)
    (hb.west_end (by linarith only [hW,hh,hs]) hg)
  let P := roof s _ _ _ _ _ (ht.chart r q)
  refine side R hs hd hd' rfl (by dsimp [R]; linarith only [hs])
    (by dsimp [R]; linarith only [hs]) (by linarith only [hs])
    (by dsimp [R]; linarith only [hs]) hb.lower hb.upper L P ?_ ?_ ?_
  · change 6*ρ*s ≤ 2*s-0
    unfold ρ
    linarith only [hs]
  · intro x hx hy hx'
    have hl : -s + -(3*d) < x.re := hx'.1
    have hi : -s/16 + -(3*d) < x.im := hx'.2.2
    rcases hx.2.2.2.2 with hm|hm
    · rw [abs_of_neg hx.2.1] at hm
      linarith only [hm,hg,hl,hs,hd']
    exact (abs_lt.mpr ⟨by linarith only [hi,hg,hs,hd'],by linarith only [hy,hg,hs]⟩).not_ge hm
  intro x hx hf hn y hy hc
  have hi : -s/16-d ≤ x.im := by linarith only [show -s/16 + -d < x.im from hf.2.2]
  rcases R.edges hf hn with ha|ha|ha
  · have hl : |x.re- -s| ≤ d := ha
    linarith only [(abs_le.mp hl).2,hs,(panel_low hx).1,hd']
  · exact .inr (ht.catch_top hd hd' rfl hx hy hi hc ha)
  rcases wall_end hb hd' (R := R) (by dsimp [R]; linarith only [hs]) hf ha hy hc with hu'|hu'
  · exact .inl (caught hd rfl (by rw [sub_zero,abs_of_pos (panel_low hx).1]; linarith only [hu',hd])
      (by linarith only [hd,show |x.im- -s/16| ≤ d from ha]))
  have h₂ : x.re < 2*s - -d := hf.2.1
  linarith only [h₂,hu',hs,hW,hh,hd']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
