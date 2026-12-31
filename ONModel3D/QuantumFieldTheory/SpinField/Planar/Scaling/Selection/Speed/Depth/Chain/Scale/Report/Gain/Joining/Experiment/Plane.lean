module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Shift

/-! The central subtree gives exactly the microscopic sensor used for the
energy table at every translated box, with no change of the stored trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (index tile center width)
open Recovery.Layer.Band.Tree (extent tile_combine combine_assoc index_iff)
open Seed.Extract (Plane place outside reverse)
open StatisticalMechanics

variable {N : ℕ} {u : Site} {S : Pins R}

open Recovery.Letter.Restart (Repeated)

theorem Extends.plane (h : Extends L R k) (hl : R.Separate)
    (h₁ : S.Separated) (h₂ : S.Reads v)
    (hc : ∀ σ, Extends.Agrees L k H r v (read L.region σ) (read R.region σ))
    (hr : ∀ j ∈ box N, u+j ∈ L.leaf)
    (hp : Repeated ℓ P.read)
    (hd : ∀ j : ↥(box N), ∀ d, R.down k (u+j.val) d = Recovery.Layer.Band.Tree.child m (u+j.val) d)
    (hs : ∀ j : ↥(box N), ∀ d, Placed v H P k (Recovery.Layer.Band.Tree.child m (u+j.val) d))
    (ht : ∀ j : ↥(box N), S.Tiled ℓ (k+1) (u+j.val)) :
    Plane r (Recovery.Layer.Band.Tree.iterate (fun _ => H) P k).output u N := by
  let n := combine (extent m k) ℓ
  refine ⟨hr,?_,h.remote hl h₁ h₂ hc hr ?_⟩
  · intro j d σ
    have ha := hp.iterate (K := fun _ => H) (fun _ => rfl) k
    rw [Extends.Agrees.reading hc (place hr j) d (hd j d) (hs j d) σ]
    change (Recovery.Layer.Band.Tree.iterate (fun _ => H) P k).output.read σ (Recovery.Layer.Band.Tree.child m (u+j.val) d) = _
    rw [ha σ _,ha (Seed.Reading.shift m n u σ) _,Seed.Reading.shifted]
  intro j
  have he := (ht j).cover
  rw [extent,combine_assoc] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
