module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Inset

/-! Embed the entire local query set in the common chart. Every image query has normalized side at most a quarter and normalized distance at most two from the chosen center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Shield.Layer (Issue Sensor Spot)
open Shield.Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

namespace MeshScale

structure Inclusion (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (G : Scene L ℓ M w R z σ) (n : ℕ) : Prop where
  wide : 2 ≤ (w:ℝ)
  level : N ≤ M
  small : u.side N ≤ 1/4*u.side M
  fits : ∀ s : Query L n ℓ N v R o,
    dist (u.side M • z) (u.center L (source s.val)) ≤ 2*u.side M

namespace Inclusion

variable (h : u.Inclusion g G n)

def send : Query L n ℓ N v R o ↪ Query L n ℓ M w R z where
  toFun s := ⟨s.val,transfer_query g.positive u s h.level
    ((h.fits s).trans (mul_le_mul_of_nonneg_right h.wide (u.positive _).le))⟩
  inj' _ _ he := Subtype.ext (congrArg (fun t : Query L n ℓ M w R z => t.val) he)

theorem distance (r : Issue L n → Prop) (s : Query L n ℓ N v R o) :
    dist z ((G.mesh r).center (h.send s)) ≤ 2 :=
  (u.near_iff G r _ _).mpr (h.fits s)

theorem side (r : Issue L n → Prop) (s : Query L n ℓ N v R o) :
    (G.mesh r).side (h.send s) ≤ 1/4 :=
  (u.size_iff G r _ _).mpr ((u.size_le g s).trans h.small)

theorem apart (r : Issue L n → Prop) (a b : Query L n ℓ N v R o) :
    (G.mesh r).apart (h.send a) (h.send b) ↔ (g.mesh r).apart a b :=
  (u.apart_iff G r _ _).trans (u.apart_iff g r a b).symm

theorem pairwise (r : Issue L n → Prop) {I : Finset (Query L n ℓ N v R o)}
    (ha : (I : Set _).Pairwise (g.mesh r).apart) :
    ((I.map h.send : Finset _) : Set _).Pairwise (G.mesh r).apart := by
  intro a ha' b hb' hne
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha'
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb'
  exact (h.apart r x y).mpr (ha hx hy fun he => hne (congrArg h.send he))

end Inclusion

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
