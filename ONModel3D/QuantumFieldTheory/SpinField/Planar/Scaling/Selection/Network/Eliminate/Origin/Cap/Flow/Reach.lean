module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow.Blend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Insertions start in the transition band and later ones lie near a
stored slot. The distances shrink geometrically, so all slots stay
strictly inside the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow

open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell
open Packing (sites sites_cons radius radius_pos radius_new radius_insert gap gap_le gap_le_one)
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] {s : List (E × ι)} {x y : E} {j : ι}

/-- The strain of the blended velocity for the slots `S` lives here. -/
def Zone (S : Finset E) (y : E) : Prop :=
  (59 ≤ ‖y‖ ∧ ‖y‖ ≤ 71) ∨ ∃ x ∈ S, dist y x ≤ (1/8:ℝ)*radius S x

def Reached : List (E × ι) → Prop
  | [] => True
  | (y,_)::s => Reached s ∧ Zone (sites s) y

theorem reached_cons : Reached ((y,j)::s) ↔ Reached s ∧ Zone (sites s) y := Iff.rfl

theorem Reached.band (hs : Reached s) (hh : Packing.History fraction s) :
    ∀ x ∈ sites s, 59 - ‖x‖ + (1/4)*radius (sites s) x ≤ 1/4 ∧
      ‖x‖ - 71 + (1/4)*radius (sites s) x ≤ 1/4 := by
  induction s with
  | nil => simp [sites]
  | cons a s ih =>
    obtain ⟨y,j⟩ := a
    obtain ⟨hs',hz⟩ := hs
    obtain ⟨hh',ha⟩ := hh
    have hn := ha.new fraction_pos
    have hi := ih hs' hh'
    rw [sites_cons]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [radius_new hn]
      have h₁ := gap_le_one (sites s) x
      rcases hz with hz | ⟨w,hw,hd⟩
      · exact ⟨by linarith only [hz.1,h₁],by linarith only [hz.2,h₁]⟩
      have hr := radius_pos (sites s) w
      have hg := gap_le x hw
      have ht := abs_le.mp ((abs_norm_sub_norm_le x w).trans_eq (dist_eq_norm x w).symm)
      obtain ⟨h₂,h₃⟩ := hi w hw
      exact ⟨by linarith only [h₂,hg,hd,ht.1,hr],by linarith only [h₃,hg,hd,ht.2,hr]⟩
    have hne : x ≠ y := fun he => hn (he ▸ hx)
    rw [radius_insert hne]
    have hm := min_le_left (radius (sites s) x) (dist y x)
    obtain ⟨h₂,h₃⟩ := hi x hx
    exact ⟨by linarith only [h₂,hm],by linarith only [h₃,hm]⟩

theorem Reached.norm (hs : Reached s) (hh : Packing.History fraction s) (hx : x ∈ sites s) :
    58 < ‖x‖ ∧ ‖x‖ < 72 := by
  obtain ⟨h₁,h₂⟩ := hs.band hh x hx
  have hr := radius_pos (sites s) x
  exact ⟨by linarith only [h₁,hr],by linarith only [h₂,hr]⟩

theorem Reached.zone (hs : Reached s) (hh : Packing.History fraction s) (hy : Zone (sites s) y) :
    y ∈ region E := by
  rcases hy with hy | ⟨x,hx,hd⟩
  · exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  obtain ⟨h₁,h₂⟩ := hs.norm hh hx
  have hr : radius (sites s) x ≤ 1 := gap_le_one ..
  have ht := abs_le.mp ((abs_norm_sub_norm_le y x).trans_eq (dist_eq_norm y x).symm)
  exact ⟨by linarith only [h₁,hr,hd,ht.1],by linarith only [h₂,hr,hd,ht.2]⟩

theorem Reached.inside (hs : Reached s) (hh : Packing.History fraction s) :
    ∀ x ∈ sites s, x ∈ region E :=
  fun _ hx => ⟨by linarith only [(hs.norm hh hx).1],by linarith only [(hs.norm hh hx).2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Flow
end
