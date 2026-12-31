module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Group

/-! Split an initial component into alternative placements. Labels
in one fiber exclude one another. Contact of their parent cells
is tested after the choice of placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset
open Translation.Vacuum
open scoped Classical

variable {I J X A : Type} [CommSemiring A]
    {G : Gas I} {H : Gas X} {S : Finset I} {P : I → Finset X}

def lift (G : Gas I) (π : J → I) : Gas J where
  clash x y := G.clash (π x) (π y)
  self _ := G.self _
  symm h := G.symm h

theorem projects (G : Gas I) (π : J → I) (V : Finset J) :
    Projects (lift G π) G V π := fun _ _ _ _ => Iff.rfl

structure Registration (G : Gas I) (S : Finset I) (H : Gas X) (T : Finset (Finset X))
    (J : Type) where
  domain : Finset J
  label : J → I
  site : J → Finset X
  inside : ∀ i ∈ domain, label i ∈ S
  place : Placement (lift G label) H domain site
  support : ∀ t ∈ sets H domain site, t.biUnion site ∈ T

namespace Registration

variable {T : Finset (Finset X)} (r : Registration G S H T J)

def original (v : J → A) := Translation.Vacuum.fold r.domain r.label v

def result (v : J → A) := merge (lift G r.label) H r.domain r.site v

theorem partition (v : J → A) :
    G.partition (r.original v) S = (blocks H).partition (r.result v) T :=
  ((projects G r.label r.domain).fold_eq v r.inside).symm.trans
    (r.place.merge v r.support)

end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
