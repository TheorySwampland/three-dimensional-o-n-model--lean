module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top.Bonds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Separation of a single registered family from each exterior endpoint, in the native chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} [Fintype κ] {F F' : Frame κ} {b : Book κ}
    {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {A C Δ u : ℝ}
    {U : Atlas.Space} {w y : Family} {M : Model F} {K : ℝ} {ρ t : Spacing}

open Mixed.Terminal (Same Smaller chart edit magnify law_changes)

open Registration.Patch.Cut (Packed Reaches OpenAt)
open Registration.Patch (image union Ready UnitAt)

omit [Fintype κ] in
theorem room (hk : K = 4*M.radius) {g : Graph}
    (hg : M.Valid (fun _ : _root_.Unit => U) (ρ.val/K) {()} g) :
    Reaches M U g (ρ.val/4) := by
  intro i
  refine (Arm.old hg i).trans (le_of_eq ?_)
  rw [hk]
  have hp := M.radius_pos
  field_simp

omit [Fintype κ] in
theorem own {g : Graph} {w : Atlas.Space} (hi : g.Internal M.guard F.ratio.val)
    (hw : ∀ i, g.pole i = w) : OpenAt M w g := by
  intro i
  have hh := hi i
  rw [hw i] at hh
  linarith only [hh,dist_nonneg (x := g.point i) (y := -w)]

omit [Fintype κ] in
theorem separated (h : Ready M K t) (hs : ρ.val ≤ 1/4) (z : Anchor U) {g : Graph}
    (hg : Reaches M U g (ρ.val/4)) (k : Fin F.ends.count) :
    Patch.Separated M g (image z ρ t (F.ends.outer k)) := by
  intro i j
  change Fin (F.ends.outer k).size at j
  have hv : ρ.val/2 < dist ((image z ρ t (F.ends.outer k)).point j) U :=
    Patch.away z hs (h.fit.high k j).2.le (h.fit.high k j).1
  have he := dist_triangle ((image z ρ t (F.ends.outer k)).point j) (g.point i) U
  rw [dist_comm _ (g.point i)] at he
  linarith only [hv,he,hg i,Patch.size z h.tiny F.ratio.val ρ (F.ends.outer k) j,ρ.property.le]

omit [Fintype κ] in
theorem packed (h : Ready M K t) (hs : ρ.val ≤ 1/4) (z : Anchor U)
    (k : Fin F.ends.count) : Packed M (image z ρ t (F.ends.outer k)) := by
  have hd (i) := (h.fit.high k i).2.le
  exact ⟨Patch.separate z h.tiny hs hd (h.fit.outer k),Patch.inside z h.tiny hs hd,
    fun i => (Patch.size z h.tiny F.ratio.val ρ (F.ends.outer k) i).trans
      (by linarith only [hs])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Top
end
