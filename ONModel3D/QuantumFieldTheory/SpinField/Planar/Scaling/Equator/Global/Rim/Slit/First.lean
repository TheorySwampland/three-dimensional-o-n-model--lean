module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Wall

/-! # First panel

The left end stands on the old roof. The other end lies on the
unchanged right wall, below both extreme roof lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ u v d : ℝ}

theorem first (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1/8000) (hr : 0 < r)
    (_hq : 0 < q) (_hu : q ≤ 1/8000) (hW : r ≤ W) (hw : W ≤ 5*r) (hH : r/3 ≤ H) (_hh : H ≤ r) :
    Nonempty (SlitData q₀ W (panel W H (W/2) \ panel W H W) (panel W H W) (far r q)) := by
  have hs := hr.trans_le hW
  have hi : W/15 ≤ H := by linarith only [hw,hH]
  have hl : Ridge W H (W/2) W W (W/4) (-(1/128)) :=
    ⟨hs,hi,by linarith,by linarith,by linarith,by linarith,.inl ⟨by linarith,rfl⟩⟩
  have hb : Floor H W (-W/32) := ⟨hs,hi,by linarith,le_rfl⟩
  let R : Reach := ⟨W/4,2*W,-W/32⟩
  let d := gap q₀ W/1000
  have hd : 0 < d := (cover_gap hq₀ hq₁ hs).1
  have hd' : d < W/1000000 := (cover_gap hq₀ hq₁ hs).2
  let L := roof W _ _ _ _ _ (hl.chart r q)
  let P := east W (slice W H (W/2) W) (panel W H W) (far r q) W (-W/32) (hb.east_end r q rfl)
  refine side R hs hd hd' rfl (by dsimp [R]; linarith only [hs])
    (by dsimp [R]; linarith only [hs]) (by linarith only [hs]) (by dsimp [R]; linarith only [hs])
    hb.lower hb.upper L P ?_ (fun _ => fixed_guard (R := R) hs hd' (by dsimp [R]; linarith only [hs])) ?_
  · change 6*ρ*W ≤ W-W/4
    unfold ρ
    linarith only [hs]
  intro x hx hf hn y hy hc
  have hy' : -W/16-d ≤ x.im :=
    by linarith only [hs,show -W/32 + -d < x.im from hf.2.2]
  rcases R.edges hf hn with hi|hi|hi
  · exact .inl (hl.catch_top hd hd' rfl hx hy hy' hc hi)
  · have hh : |x.re-2*W| ≤ d := hi
    linarith only [(abs_le.mp hh).1,hs,(panel_low hx).2.1,hd']
  obtain hl'|hr' := wall_end hb hd' (R := R) (by dsimp [R]; linarith only [hs]) hf hi hy hc
  · have hh : W/4 + -d < x.re := hf.1
    linarith only [hh,hl',hs,hd']
  exact .inr (caught hd rfl (abs_le.mpr
    ⟨by linarith only [hr',hd],by linarith only [(panel_low hx).2.1,hd]⟩)
      (by linarith only [hd,show |x.im- -W/32| ≤ d from hi]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
