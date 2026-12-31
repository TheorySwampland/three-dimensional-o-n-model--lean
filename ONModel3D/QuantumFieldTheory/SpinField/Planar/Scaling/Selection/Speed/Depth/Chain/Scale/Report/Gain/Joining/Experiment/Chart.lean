module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Unpriced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Plane

/-! A chart only needs to specify the lowest spin sensors. Inserting the
unchanged lower rows then produces the whole iterated central sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root.Block (tile)
open Recovery.Letter.Restart (Repeated)
open Seed.Extract (Plane)

namespace Rows

variable {v : Rows (L.grow (k+1)) B} {S : Pins (L.grow (k+1))}

def BaseCell (v : Rows R B) (S : Pins R) (P : Sensor B 0 ℓ) (z : Site) :=
  ∀ hz : z ∈ R.leaf, ∀ d : ↥(box m),
    tile 0 ℓ (child m z d) ⊆ S (⟨z,hz⟩,d) ∧
      ∀ σ, v.sensor ⟨z,hz⟩ d (read R.region σ) = P.read σ (child m z d)

def Central (v : Rows R B) (S : Pins R) (P : Sensor B 0 ℓ) : ℕ → Site → Prop
  | 0, z => BaseCell v S P z
  | i+1, z => ∀ d, Central v S P i (child m z d)

omit [Nonempty B] in
theorem Central.tiled (h : Central v S P i z) (hs : i ≤ k+1)
    (hz : (i,z) ∈ (L.grow (k+1)).nodes) : S.Tiled ℓ i z := by
  induction i generalizing z with
  | zero =>
    have h₀ := ((L.grow _).base z).mp hz
    exact .leaf h₀ (fun d => (h h₀ d).1)
  | succ i ih =>
    have hd := L.below (n := k+1) (i := i) hs z
    refine .parent hd fun d => ih (h d) (Nat.le_of_succ_le hs) ?_
    rw [← hd]
    exact (L.grow _).closed _ _ hz d

omit [Nonempty B] in
theorem Central.placed (h : Central v S P i z) (hs : i ≤ k)
    (hz : (i,z) ∈ (L.grow (k+1)).nodes) (H : Word B m → Law B) :
    Placed (v.original H k) H P i z := by
  induction i generalizing z with
  | zero =>
    have h₀ := ((L.grow _).base z).mp hz
    exact .leaf h₀ (fun d => (h h₀ d).2)
  | succ i ih =>
    have hi := Nat.le_of_succ_le hs
    have hd := L.below (Nat.lt_succ_of_le hi) z
    refine .parent (ite_eq_left hi) hd fun d => ih (h d) hi ?_
    rw [← hd]
    exact (L.grow _).closed _ _ hz d

theorem plane (hl : L.Separate) (h₁ : S.Separated) (h₂ : S.Reads v)
    (hp : Repeated ℓ P.read) {u : Site} {N : ℕ}
    (hr : ∀ j ∈ box N, u+j ∈ L.leaf)
    (ha : ∀ j ∈ box N, Central v S P (k+1) (u+j)) (H : Word B m → Law B) :
    Plane (v.top H) (Recovery.Layer.Band.Tree.iterate (fun _ => H) P k).output u N := by
  have hz (j : ↥(box N)) := (L.priced k _).mpr (hr j.val j.property)
  have hd (j : ↥(box N)) := L.below (Nat.lt_succ_self k) (u+j.val)
  refine (L.embedding k).plane (v := v.original H k) (L.grow_separate hl _) h₁ h₂
    (v.top_agrees H) hr hp hd ?_ ?_
  · intro j d
    refine Central.placed (ha j.val j.property d) le_rfl ?_ H
    rw [← hd j]
    exact (L.grow _).closed _ _ (hz j) d
  exact fun j => (ha _ j.property).tiled le_rfl (hz j)

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
