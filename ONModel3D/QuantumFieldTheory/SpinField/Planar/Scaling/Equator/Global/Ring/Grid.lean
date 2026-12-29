module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Definition
import Mathlib.Tactic.Linarith

/-! A rectangular cut through the neighbouring cells. No case analysis
on the 256 possible masks is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

open Set Rim

variable {w h s R q : ℝ} {b : ℤ → ℤ → Prop}

theorem inside (hw : s ≤ w) (hh : s ≤ h) :
    ∀ z ∈ center w h, Loop.depth w h z ≤ -(s/2) := by
  rintro z ⟨hz,hz'⟩
  exact max_le (by linarith only [hw,hz]) (by linarith only [hh,hz'])

theorem outside (hw : s ≤ w) (hh : s ≤ h) :
    ∀ z ∈ (center (3*w) (3*h))ᶜ, s/2 ≤ Loop.depth w h z := by
  intro z hz
  refine le_of_not_gt fun he => hz ?_
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp he
  exact ⟨by linarith only [h₁,hw],by linarith only [h₂,hh]⟩

def belt (hq : 0 < q) (hu : q ≤ 1/8000) (hs : 0 < s)
    (hw : s ≤ w) (hh : s ≤ h) (hwR : w ≤ R) (hhR : h ≤ R) (hb : ¬ b 0 0) :
    Belt (Key b) q s R (center w h) (cells w h b) (center (3*w) (3*h))ᶜ where
  W := Loop.W q s w h (cells w h b)
  K := Loop.K q s w h (cells w h b)
  o := 0
  port := port hs hw hh
  span := by
    intro i j hij
    apply le_trans _ (separated hs hw hh (show i.val ≠ j.val from
      fun he => hij (Subtype.ext he)))
    unfold ρ
    linarith
  hW := Loop.subset_W ..
  hK := Loop.subset_K ..
  hAT := disjoint_left.mpr fun _ hz hv => hv
    ⟨by linarith only [hz.1,hw,hs],by linarith only [hz.2,hh,hs]⟩
  hAC := disjoint_center w h hb
  hTC := disjoint_left.mpr fun _ hz hc => hz ⟨hc.1,hc.2.1⟩
  extent := fun z hz => by
    rw [sub_zero]
    exact Loop.extent (C := cells w h b) hq hu hs hw hh hwR hhR (inside hw hh) z hz
  split := Loop.split hq hu hs (inside hw hh) (outside hw hh)
  guard := Loop.guard hq hu hs (inside hw hh) (outside hw hh)
  far := by
    intro z hz hfar v hv
    apply le_of_not_gt
    intro hd
    obtain ⟨i,hi⟩ := boundary hs hq hu hw hh hz (fun h => hv (Or.inr h)) hd
    exact hi.not_ge (hfar i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
