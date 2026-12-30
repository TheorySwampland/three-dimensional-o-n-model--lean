module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Change

/-! All parameter values and all directions are kept in one
simple function. In particular the partition is independent of the
posterior law being read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal

open MeasureTheory Finset
open scoped Classical
open Network Diagram Cut Filter
open scoped Topology

variable {α β κ : Type} [Fintype κ] [DecidableEq κ] {s : Shape} {A B : ℝ}
    {X Y : Type*} {U : Type*} [MeasurableSpace U]

omit [Fintype κ] [DecidableEq κ] in
theorem finish (P : Program α β)
    {g : U → Slot α β → Y → X → WordJet.Direction}
    (h : ∀ v, Simple fun u => g u v) :
    Simple fun u y x => P.finish PowerSeries.C (fun v => g u v y x) := by
  have hs : Simple (fun u i j => g u (P.item i j)) :=
    Simple.pi fun i => Simple.pi fun j => h _
  simp only [Program.finish_eq_sum]
  exact hs.map fun f y x => ∑ i, PowerSeries.C (P.weight i) * ∏ j, f i j y x

omit [Fintype κ] [DecidableEq κ] in
theorem mean (P : Program α β)
    {p : U → Multiset α → Y → X → WordJet.Direction}
    (h : ∀ w, Simple fun u => p u w) :
    Simple fun u y x => P.mean PowerSeries.C (fun w => p u w y x) := by
  have hs : Simple (fun u i => p u (P.free i)) := Simple.pi fun i => h _
  exact hs.map fun f y x => ∑ i, PowerSeries.C (P.weight i) * f i y x

theorem slot (S : Scheme s α (Key s κ) κ)
    {p : U → Multiset α → Y → X → WordJet.Direction}
    (h : ∀ w, Simple fun u => p u w) (v : Slot α (Key s κ)) :
    Simple fun u y => S.slot (fun w => p u w y) v := by
  rcases v with w | ⟨i,m,k,l⟩
  · exact h w
  let W := S.wall i m
  let e := fun u a b y x => W.matrix PowerSeries.C (fun w => p u w y x) a b
  have he : Simple e := Simple.pi fun a => Simple.pi fun b =>
    mean ((W.outside a).mul (W.inside b)) h
  exact he.map fun f y x => Arm.inverse (Matrix.of fun a b => f a b y x) k l

theorem series (S : Scheme s α (Key s κ) κ) (hA : 2 ≤ A) (hB : A^2 < B)
    {p : Drawing A B s → Multiset α → Y → X → WordJet.Direction}
    (h : ∀ w, Simple fun u => p u w) :
    Simple fun u y x => S.series (fun w => p u w y) A B u.val x := by
  let g := fun u v y => S.slot (fun w => p u w y) v
  exact (program S hA hB).bind
    (fun P u y x => P.finish PowerSeries.C (fun v => g u v y x)) fun P =>
      finish P (g := g) (slot S h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal
end
