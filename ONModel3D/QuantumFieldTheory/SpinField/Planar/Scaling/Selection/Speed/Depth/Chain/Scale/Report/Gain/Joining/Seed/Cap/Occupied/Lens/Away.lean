module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Admission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Seat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A side retains its own graph up to its furthest occupied
radius. The first pass uses the larger fitted frame on the same
support. No condition on an unvisited outer scale is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket
open QFTInfra.Foundation (Point)

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U R K : ℝ} {g : Graph}
    {v : View F c r} {M : Spherical.Projection.Registration.Model F}

structure Away (v : View F c r) (M : Spherical.Projection.Registration.Model F)
    (U R : ℝ) (g : Graph) : Prop where
  full : Folded.Full M g
  clear : g.Clearance M.guard F.ratio.val v.axis
  remote : v.remote U g
  pos : 0 < R
  bound : ∀ i, dist (g.point i) (-v.axis) ≤ R

def stretch (F : Frame κ) (K : ℝ) := 1 + 16*K*(36*F.period)

theorem stretch_one (F : Frame κ) (hK : 0 < K) : 1 ≤ stretch F K := by
  have hp := F.period_pos
  unfold stretch
  exact le_add_of_nonneg_right (by positivity)

namespace Away

variable (h : Away v M U R g)

theorem safe (h : Away v M U R g) : g.Safe F.ratio.val v.axis := by
  intro i
  exact (le_mul_of_one_le_left (g.final_pos F.ratio_ge i).le M.guard_pos).trans (h.clear i)

include h in
theorem setup (hf : Fit {F with protect := U}) (hd : 16*(U*F.period) ≤ M.guard) :
    Spherical.Mixed.Pocket.Setup g v.axis {F with protect := U} M.guard := by
  refine ⟨hf,v.norm_axis,?_,h.full.internal,h.full.safety,hd⟩
  intro i
  change M.guard/2 * g.finalScale F.ratio.val i ≤ _
  linarith only [h.clear i,dist_nonneg (x := g.point i) (y := -v.axis)]

include h in
theorem domain (hK : 0 < K) :
    Spherical.Mixed.Pocket.Domain g {F with protect := U} M.guard (16*K) (stretch F K*R) := by
  refine ⟨h.full.small_center,?_,fun i _ => h.full.small i,?_⟩
  · intro i _
    have he := h.full.tuned i
    change F.period ^ F.octave (g.word.2 i).first = _ at he
    change Mixed.OnGrid F (g.word.2 i).seat
    unfold Mixed.OnGrid
    cases hh : g.word.2 i <;> rw [hh] at he <;> exact he
  intro i _
  have he := (h.safe i).trans (h.bound i)
  have ht := F.period_pos
  change 16*K*(36*F.period*g.finalScale F.ratio.val i) ≤ _
  unfold stretch
  linarith only [h.pos,mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (16*K)*(36*F.period))]

end Away

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
