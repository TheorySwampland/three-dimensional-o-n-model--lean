module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Wall

/-! # A U-shaped cut between two active roofs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ : ℝ}

theorem middle (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1/8000) (hr : 0 < r)
    (_hq : 0 < q) (_hu : q ≤ 1/8000) (_hW : r ≤ W) (hw : W ≤ 5*r) (hH : r/3 ≤ H) (_hh : H ≤ r)
    (hs : 0 < s) (hs' : s ≤ W/4) :
    Nonempty (SlitData q₀ s (panel W H s \ panel W H (2*s)) (panel W H (2*s)) (far r q)) := by
  have hi : s/15 ≤ H := by linarith only [hw,hH,hs',hr]
  have hl : Ridge W H s (2*s) s (s/2) (-(1/128)) :=
    ⟨hs,hi,by linarith,by linarith,by linarith,by linarith,.inl ⟨by linarith,rfl⟩⟩
  have hh : Ridge W H s (2*s) s (3*s) (1/128) :=
    ⟨hs,hi,by linarith,by linarith,le_refl _,by linarith,.inr ⟨by linarith,rfl⟩⟩
  have hb : Floor H s (-s/16) := ⟨hs,hi,le_refl _,by linarith⟩
  let R : Reach := ⟨s/2,3*s,-s/16⟩
  let d := gap q₀ s/1000
  have hd : 0 < d := (cover_gap hq₀ hq₁ hs).1
  have hd' : d < s/1000000 := (cover_gap hq₀ hq₁ hs).2
  let L := roof s _ _ _ _ _ (hl.chart r q)
  let P := roof s _ _ _ _ _ (hh.chart r q)
  refine side R hs hd hd' rfl (by dsimp [R]; linarith only [hs])
    (by dsimp [R]; linarith only [hs]) le_rfl le_rfl hb.lower hb.upper L P ?_
    (fun _ => fixed_guard (R := R) hs hd' (by dsimp [R]; linarith only [hs])) ?_
  · change 6*ρ*s ≤ 3*s-s/2
    unfold ρ
    linarith only [hs]
  intro x hx hf hn y hy hc
  have hy' : -s/16-d ≤ x.im := by linarith only [show -s/16 + -d < x.im from hf.2.2]
  rcases R.edges hf hn with hi|hi|hi
  · exact .inl (hl.catch_top hd hd' rfl hx hy hy' hc hi)
  · exact .inr (hh.catch_top hd hd' rfl hx hy hy' hc hi)
  rcases wall_end hb hd' (R := R) le_rfl hf hi hy hc with ht|ht
  · have h₁ : s/2 + -d < x.re := hf.1
    linarith only [h₁,ht,hs,hd']
  have h₂ : x.re < 3*s - -d := hf.2.1
  linarith only [h₂,ht,hs',hs,hd']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
