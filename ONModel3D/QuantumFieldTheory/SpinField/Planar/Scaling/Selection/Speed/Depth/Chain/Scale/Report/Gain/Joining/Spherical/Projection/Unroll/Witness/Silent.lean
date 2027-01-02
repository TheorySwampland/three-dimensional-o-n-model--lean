module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support
import Mathlib.Tactic.Linarith

/-! Vanishing on separated exterior graphs is invariant under spatial reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll.Witness

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Pressure.Convolution (Carried)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Raw l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)

local notation "z₀" => Anchor.cell x

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure Silent (M : Model F) (p : Grade.Raw l book η C A Δ)
    (x : Cell n) (y : N Graph) : Prop where
  support : Carried (M.Valid Cell.center (1/(n:ℝ)) {x}) y
  vanish : ∀ O : Graph, F.Tuned O.word → Plain O.word → Patch.Cut.Packed M O →
    (∀ j, M.radius*(1/(n:ℝ)) + M.guard*O.finalScale F.ratio.val j < dist (O.point j) x.center) →
    ∃ L : Table.Map Graph, (∀ g, M.Valid Cell.center (1/(n:ℝ)) {x} g →
      N.eval _ (M.raw (1/(n:ℝ)) g) L = Mixed.Magnetic.Raw.globalAt p M (Patch.union g O)) ∧
      N.eval _ y L = 0

omit [Fintype κ] in
theorem joined {x : Cell n} {O : Graph} (hr : M.radius*σ ≤ 1)
    (hO : Patch.Cut.Packed M O)
    (hd : ∀ j, M.radius*σ + M.guard*O.finalScale B j < dist (O.point j) x.center)
    (hg : M.Valid Cell.center σ {x} g) : Patch.Cut.Packed M (Patch.union g O) := by
  have h₁ (i) : dist (g.point i) x.center + M.guard*g.finalScale B i ≤ M.radius*σ :=
    Arm.old hg i
  have h₂ : Patch.Cut.Packed M g :=
    ⟨hg.2.1,hg.2.2.1,fun i => by
      linarith only [h₁ i,hr,dist_nonneg (x := g.point i) (y := x.center)]⟩
  refine h₂.union hO fun i j => ?_
  have ht := dist_triangle (O.point j) (g.point i) x.center
  rw [dist_comm (O.point j) (g.point i)] at ht
  linarith only [ht,hd j,h₁ i]

open Calibration.Symmetry.Cube (Coherent)

variable {p} {y : N Graph}

theorem Silent.mirror {x : Cell n} (hy : Silent M p x y) (hf : Fit F)
    (he : F.ends = book.ends) (hc : Coherent book) (hr : M.radius*σ ≤ 1) :
    Silent M p x.mirror (Reflected.reflect y) := by
  constructor
  · intro T hT
    rw [← eval_reversed]
    refine hy.support _ fun g hg => ?_
    have ht := Reflected.cells hg
    rw [image_singleton] at ht
    rw [reversed,N.pre_apply]
    exact hT g.mirror ht
  intro O ht hp ho hd
  have hO : Patch.Cut.Packed M O.mirror :=
    ⟨Reflected.protect ho.safety,Reflected.internal ho.internal,Reflected.small ho.small⟩
  have h₁ (j : Fin O.word.1) :
      M.radius*σ + M.guard*O.mirror.finalScale B j < dist (O.mirror.point j) x.center := by
    have h₂ := hd j
    rw [Cell.center_mirror] at h₂
    rw [Reflected.final,Reflected.point,← Atlas.flip_twice x.center,Atlas.flip_dist]
    exact h₂
  have h₂ : Plain O.mirror.word := fun j => (Graph.mirror_marks _).trans (hp j)
  obtain ⟨L,hL,h₀⟩ := hy.vanish O.mirror (Reflected.tuned ht) h₂ hO h₁
  refine ⟨reversed L,?_,?_⟩
  · intro g hg
    have hv := Reflected.cells hg
    rw [image_singleton,Cell.mirror_mirror] at hv
    have hj := joined hr ho hd hg
    have hu := Mixed.Magnetic.Raw.globalAt_mirror_of_protected (m := M)
      hf he hc p hj.safety hj.internal hj.small
    rw [Graph.mirror_union] at hu
    rw [eval_reversed,Reflected.raw,hL _ hv,hu]
  rw [eval_reversed,Reflected.twice,h₀]

end Unroll.Witness

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
