module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Admit

/-! The new activities are exact sums over connected families of
admissible objects. The same rule works for shifted registration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset
open Translation.Vacuum
open scoped Classical

variable {I J X A : Type} [CommSemiring A]
    {G : Gas I} {H : Gas X} {S : Finset I} {P : I → Finset X}

def sets (H : Gas X) (S : Finset I) (P : I → Finset X) :=
  pieces (touch H P) S

def merge (G : Gas I) (H : Gas X) (S : Finset I) (P : I → Finset X)
    (V : I → A) : Finset X → A :=
  Translation.Vacuum.fold (sets H S P) (fun t => t.biUnion P) (compatibleProduct G V)

theorem Placement.group (h : Placement G H S P) (V : I → A) :
    G.partition V S = (blocks (touch H P)).partition (compatibleProduct G V) (sets H S P) := by
  rw [partition]
  exact regroup (touch H P) S (compatibleProduct G V) (empty G V)
    fun _ hs _ ht he => union V (h.separate hs ht he)

theorem Placement.merge (h : Placement G H S P) (V : I → A)
    {T : Finset (Finset X)} (ht : ∀ t ∈ sets H S P, t.biUnion P ∈ T) :
    G.partition V S = (blocks H).partition (Fusion.merge G H S P V) T :=
  (h.group V).trans ((project_support H P S h.occupied).fold_eq _ ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
