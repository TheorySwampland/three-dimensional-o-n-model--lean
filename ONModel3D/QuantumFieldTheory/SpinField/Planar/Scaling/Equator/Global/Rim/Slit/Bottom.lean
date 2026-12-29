module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Bottom.Tip

/-! # A straight cut between the two vertical bed walls -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ : ℝ}

variable {t : ℝ}

theorem bottom (hq₀ : 0 < q₀) (hq₁ : q₀ ≤ 1/8000) (hr : 0 < r) (ht : |t| ≤ 1/256) :
    Nonempty (SlitData q₀ r (bed r t r \ bed r t (r/3)) (bed r t (r/3)) (deep r)) := by
  let R : Reach := ⟨-5*r,5*r,r/8⟩
  let d := gap q₀ r/1000
  have hd : 0 < d := (cover_gap hq₀ hq₁ hr).1
  have hd' : d < r/1000000 := (cover_gap hq₀ hq₁ hr).2
  let L := west r _ _ _ _ _ (base_west hr ht)
  let P := east r _ _ _ _ _ (base_east hr ht)
  refine R.build hr hd (by linarith only [hr,hd']) rfl L P (separated _ _ ?_)
    ?_ ?_ ?_ (disjoint_left.mpr fun _ h => h.2)
    (disjoint_left.mpr fun _ h h' => h.2.2.not_ge h'.2.1.le) ?_
  · change 6*ρ*r ≤ 4*r- -4*r
    unfold ρ
    linarith only [hr]
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := below hr ht hx.1
    have he : r/3 + t*x.re ≤ x.im := le_of_not_gt fun hy => hx.2 ⟨hx.1.1,h₁,hy⟩
    have h₄ := abs_lt.mp hx.1.1
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · dsimp [R]; linarith only [hr,hd',h₄.1]
    · dsimp [R]; linarith only [hr,hd',h₄.2]
    · dsimp [R]; linarith only [hr,hd',h₃,he]
    · linarith only [hr,hx.1.1]
    rw [abs_of_pos h₁]
    linarith only [hr,h₂]
  · intro x hx _ hf
    have hh : r/8 + -(3*d) < x.im := hf.2.2
    linarith only [hr,hd',hh,hx.2.2]
  · intro x hx _
    have hmem : x ∈ bed r t r :=
      ⟨hx.1,hx.2.1,by linarith only [hr,hx.2.2]⟩
    have hi := below hr ht hmem
    exact ⟨by linarith only [hr,hx.1],by rw [abs_of_pos hi.1]; linarith only [hi.2.1,hr]⟩
  intro x hx hf hn y hy hc
  have hrx := abs_lt.mp hx.1
  have hv : |x.im-r/8| ≤ d := by
    rcases R.edges hf hn with hl|hl|hl
    · have hb : |x.re- -5*r| ≤ d := hl
      linarith only [hr,hd',hrx.1,(abs_le.mp hb).2]
    · have hb : |x.re-5*r| ≤ d := hl
      linarith only [hr,hd',hrx.2,(abs_le.mp hb).1]
    exact hl
  have hx₁ := abs_lt.mp hc.1
  have hx₂ := abs_lt.mp hc.2
  have hs : |y.re| ≤ 5*r := abs_le.mpr ⟨by linarith only [hx₁,hrx,hr,hd'],
    by linarith only [hx₁,hrx,hr,hd']⟩
  have hs' : |y.im-r/8| ≤ r/1000 := abs_le.mpr
    ⟨by linarith only [hx₂,(abs_le.mp hv).1,hr,hd'],
     by linarith only [hx₂,(abs_le.mp hv).2,hr,hd']⟩
  have hu : ¬ |y.re| < 4*r := fun hh => hy ((low_strip hr ht y hs hs').1.mpr hh)
  rw [abs_lt,not_and_or] at hu
  rcases hu with hh|hh
  · apply Or.inl
    exact caught hd rfl (abs_le.mpr ⟨by linarith only [hrx.1,hd],
      by linarith only [hx₁.2,hh,hd]⟩) (by linarith only [hd,hv])
  apply Or.inr
  exact caught hd rfl (abs_le.mpr ⟨by linarith only [hx₁.1,hh,hd],
    by linarith only [hrx.2,hd]⟩) (by linarith only [hd,hv])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
