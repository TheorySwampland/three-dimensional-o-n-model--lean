module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Change the support and the cutoff of a measure without changing
its spherical graph. The ratio of the two weights is included in
the map on normal functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


namespace Model

variable (M : Model F)

theorem measurable_price (s : ℝ) : Measurable (M.price s) := by
  have hm : Measurable (fun g : Graph => count g.word.2) :=
    (show Measurable (fun w : Flow.Family => count w.2) from
      measurable_family fun _ => measurable_count).comp Graph.measurable_word
  have hn := measurable_length.comp Graph.measurable_word
  have hi : Measurable (fun g : Graph => extent F g s) :=
    ((measurable_const.add ((measurable_from_nat (f := fun m => (m:ℝ))).comp hn)).add
      ((measurable_from_nat (f := fun m => (m:ℝ))).comp hm)).add ((Graph.measurable_gap s).const_mul _)
  exact (((measurable_from_nat (f := fun m => M.cost^m)).comp hn).mul ((measurable_from_nat (f := fun m => M.mark^m)).comp hm)).mul
    (hi.const_mul _).exp

variable {M} {u : I → Atlas.Space} {v : J → Atlas.Space}
    {S : Finset I} {T : Finset J} {C : ℝ}

theorem recenter {g : Graph} (h : M.Valid u s S g)
    (hc : ∀ i ∈ S, ∃ j ∈ T, dist (u i) (v j) + M.radius*s ≤ M.radius*r) :
    M.Valid v r T g := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i => ?_⟩
  obtain ⟨x,hx,ht⟩ := h.2.2.2.2 i
  obtain ⟨y,hy,he⟩ := hc x hx
  exact ⟨y,hy,by linarith only [ht,he,dist_triangle (g.point i) (u x) (v y)]⟩

variable (h : ∀ x : M.Label u s S, M.Valid v r T x.val)
    (hc : 0 ≤ C) (hp : ∀ x : M.Label u s S, M.price r x.val ≤ C*M.price s x.val)

abbrev keep (x : M.Label u s S) : M.Label v r T := ⟨x.val,h x⟩

include hp in
theorem ratio (x : M.Label u s S) :
    |M.price r x.val / M.price s x.val| ≤ C := by
  rw [abs_of_pos (div_pos (M.price_pos _ _) (M.price_pos _ _)),div_le_iff₀ (M.price_pos _ _)]
  exact hp x

def transfer : M.support u s S →L[ℝ] M.support v r T :=
  N.push (keep h) (fun x => M.price r x.val / M.price s x.val)
    (measurable_subtypeVal.subtype_mk) (((M.measurable_price r).comp measurable_subtypeVal).div
      ((M.measurable_price s).comp measurable_subtypeVal)) hc (ratio hp)

theorem bound : ‖transfer h hc hp‖ ≤ C := N.norm_push_le _ _ _ _ _ _

theorem transfer_atom (x : M.Label u s S) :
    transfer h hc hp (M.atom x) = M.atom (keep h x) := by
  rw [transfer,atom,map_smul,N.push_dirac,smul_smul,mul_div_cancel₀ _ (M.price_pos _ _).ne']
  rfl

end Model

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
