module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Measure

/-! Describe the smaller cap by the bounded tests that vanish on it.
This formulation works at the full registration price, and commutes
with reflection even when the child is on the negative side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Finset

def Focus (M : Model F) (n : ℕ) (v : Space) (y : N Graph) : Prop :=
  ∀ L : Table.Map Graph, (∀ g, Tight M n v g →
    N.eval _ (M.raw (1/(n:ℝ)) g) L = 0) → N.eval _ y L = 0

namespace Focus

variable {y y' : N Graph}

theorem raw (hg : Tight M n v g) : Focus M n v (M.raw σ g) := fun _ hl => hl _ hg

theorem zero : Focus M n v 0 := by
  intro L _
  rw [map_zero]
  rfl

theorem add (hy : Focus M n v y) (hz : Focus M n v y') :
    Focus M n v (y+y') := by
  intro L hl
  rw [map_add,_root_.add_apply,hy L hl,hz L hl,add_zero]

theorem smul (c : ℝ) (hy : Focus M n v y) : Focus M n v (c • y) := by
  intro L hl
  rw [map_smul,_root_.smul_apply,hy L hl,smul_zero]

theorem sum {ι : Type} (s : Finset ι) {f : ι → N Graph} (hf : ∀ i ∈ s, Focus M n v (f i)) :
    Focus M n v (∑ i ∈ s, f i) := by
  intro L hl
  rw [map_sum,_root_.sum_apply]
  exact sum_eq_zero fun i hi => hf i hi L hl

theorem mirror (hy : Focus M n v y) : Focus M n (Atlas.flip v) (Reflected.reflect y) := by
  intro L hl
  rw [Reflected.reflect,N.eval_reindex]
  refine hy _ fun g hg => ?_
  rw [← N.eval_reindex]
  change N.eval _ (Reflected.reflect (M.raw σ g)) L = _
  rw [Reflected.raw]
  exact hl _ (Reflected.valid hg)

include h in
theorem parent {x : Cell (n*b)} (hy : Focus M n x.center y) :
    M.forget Cell.center σ {Cell.parent h.pos x}
      (M.restrict Cell.center σ {Cell.parent h.pos x} y) = y := by
  apply N.ext
  intro L
  obtain ⟨R,hR⟩ := Footprint.reduce_test M Cell.center σ (Cell.parent h.pos x) L
  rw [hR,← sub_eq_zero,← map_sub]
  refine hy (R-L) fun g hg => ?_
  let u : M.Label Cell.center σ {Cell.parent h.pos x} := ⟨g,tight_parent h hg⟩
  rw [map_sub,← hR,M.restrict_raw _ _ _ u,M.forget_atom,sub_self]

end Focus

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
