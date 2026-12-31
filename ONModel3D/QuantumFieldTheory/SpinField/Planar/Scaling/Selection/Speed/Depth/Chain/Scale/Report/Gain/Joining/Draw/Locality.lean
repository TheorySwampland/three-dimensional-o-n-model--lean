module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Reading

/-! Local marginals on both scales. The selection of the near
branch for a score is independent of the phase. For a fine slice
the center is the parent of its designated fine site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)
open Trial (Nearby Distant)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}
variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}

variable [Fintype C] {a' : ℕ}

namespace Schedule

variable (h : Schedule W p l t H f r) (hw : W.Presents J u v F p l L' L κ D)
    (g : Fits m l H d L' L a' a R' R)

include g

theorem local_near (hi : i ∈ box (3*R+2*L)) (he : i ∈ box (2*R+2*a)) :
    Nearby (h.sample hw.complete J.Q) (J.A t i) i a :=
  h.nearby_of hw g.wide g.path he fun _ _ => hw.localA g hi

theorem local_far (hi : i ∈ box (3*R+2*L)) (he : i ∉ box (2*R+2*a)) :
    Distant (h.sample hw.complete J.Q) (J.A t i) :=
  h.distant_of hw g.wide g.path he fun _ _ _ => hw.localA g hi

theorem local_fine (j : Site) :
    (∃ i ∈ box (3*R+2*L), Nearby (h.sample hw.complete J.Q)
      (slice j a' ∘ J.X) i a) ∨ Distant (h.sample hw.complete J.Q) (slice j a' ∘ J.X) := by
  let i := Block.index 0 m j
  by_cases he : i ∈ box (2*R+2*a)
  · have hx : i ∈ box (3*R+2*L) := box_subset (by have := g.wide; omega) he
    exact .inl ⟨i,hx,h.nearby_of hw g.wide g.path he fun _ _ hc =>
      hw.agreement g.fine (Or.inr (g.cover hx)) hc⟩
  exact .inr (h.distant_of hw g.wide g.path he fun _ _ h₀ hc =>
    hw.agreement g.fine (Or.inl h₀) hc)

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
