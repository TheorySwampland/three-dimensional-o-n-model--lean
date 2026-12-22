module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak.Exchange

/-! After exchange a mark is either demoted to an ordinary leg or
left intact with an extra negative endpoint on its dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak

open Bridge.Arm StatisticalMechanics.PhaseDiagram XY
open Dipole.Label (cut cut_bound leg_cut label_remove labels_append)
open MeasureTheory NearLeg NearLeg.Mirror
open NearLeg.Label (Location Layout zone localSites far_ne)
open Dipole.Label (Far)
open Encounter

variable {X Y T P : List Site} {x t a : Site} {r d : ℕ}

namespace Spaced

theorem endpoint (s : Spaced P t d r) {z : Site} (hz : z ∈ P) : ¬zone r z t :=
  fun he => far_ne s.pos (he.boundary (s.last _ hz)) rfl

theorem exchanged (s : Spaced (X++Y) t d r) (hx : x ∈ X) (ha : Offset r x a) :
    Layout (s.location (List.mem_append_left _ hx) (.inr ha)).domain X Y [] [a,t] := by
  have hp (z) (hz : z ∈ X) := List.mem_append_left Y hz
  have hn (z) (hz : z ∈ Y) := List.mem_append_right X hz
  refine ⟨s.nodup,⟨hp,by simp,?_⟩,⟨hn,?_,by simp⟩,by simp,?_,by simp⟩
  · intro z hz he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact far_ne s.pos (s.inward (hp _ hx) (hp _ hz) ha) rfl
    exact s.endpoint (hp _ hz) (.inl rfl)
  · intro z hz u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · exact s.outer (hp _ hx) ha.dist.le (hn _ hz)
        ((List.nodup_append.mp s.nodup).2.2 _ hx _ hz)
    exact s.endpoint (hn _ hz)
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    exact hu.elim (fun h => .inr (.inl h)) (fun h => .inl h)

theorem demoted (s : Spaced (X++Y) t d r) (hx : X.Perm (x::T)) :
    Layout (s.location (List.mem_append_left _ (tail_of_perm hx).1)
      (.inl (rfl : x = x))).domain T Y [x] [t] := by
  have h := (hx.append_right Y).nodup_iff.mp s.nodup
  have hp (z) (hz : z ∈ T) := List.mem_append_left Y ((tail_of_perm hx).2 hz)
  have hn (z) (hz : z ∈ Y) := List.mem_append_right X hz
  have hu := List.mem_append_left Y (tail_of_perm hx).1
  refine ⟨(List.nodup_cons.mp h).2,⟨hp,?_,?_⟩,⟨hn,?_,?_⟩,?_,?_,?_⟩
  · intro z hz u he
    obtain rfl := List.mem_singleton.mp he
    exact s.outer hu (by rw [dist_self]; positivity) (hp _ hz)
      (fun he => (List.nodup_cons.mp h).1 (he.symm ▸ List.mem_append_left _ hz))
  · intro z hz he
    obtain rfl := List.mem_singleton.mp he
    exact s.endpoint (hp _ hz) (.inl rfl)
  · intro z hz u he
    obtain rfl := List.mem_singleton.mp he
    exact s.endpoint (hn _ hz)
  · intro z hz he
    exact (List.nodup_cons.mp h).1 ((List.mem_singleton.mp he) ▸ List.mem_append_right _ hz)
  · intro u he
    exact .inr (.inl (List.mem_singleton.mp he))
  · intro u he
    exact .inl (List.mem_singleton.mp he)
  intro u he he'
  exact s.endpoint hu (.inl ((List.mem_singleton.mp he').symm.trans (List.mem_singleton.mp he)))

end Spaced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Weak
end
