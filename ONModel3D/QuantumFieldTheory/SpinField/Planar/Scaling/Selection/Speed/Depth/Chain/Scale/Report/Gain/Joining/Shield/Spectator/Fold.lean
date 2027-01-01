module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Load

/-! Every child test can be recentered before multiplying the readings. The selected variable, if present, enters in exactly one factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

open QFTInfra.Foundation (Point)
open Stress (position)
open Network.Mobius.Table (position_sub)
variable {O : Set (Point 2)} {p : Option (Chain s)}

open Network.Diagram.Forest (children subtree length)
variable {i j : Branch s} {a : Option (Branch s)}

variable {I : Type} [Nonempty I] {v : I → Observable}
    (hv : ∀ t, IsBoundedObservable (v t))
    (hl : ∀ t, DependsOn (v t) (position (spacing T) ⁻¹' O))
    (g : Place R A B x p O) {K L D : ℝ}

omit [Nonempty I] in
include hv hl hν in
theorem local_load (x : Data s) (p : Option (Chain s)) (a : Option (Branch s)) :
    Load ν (domain O p T x a) v (fun t => view (v t) p T x a) (target p = a) 1 := by
  constructor
  · intro ha
    simp only [view,ite_eq_right ha]
    exact Plain.one
  intro ha
  simp only [view,domain,ite_eq_left ha]
  exact (Opened.base (P := position (spacing T) ⁻¹' O) hv hl).translated hν _

def foldAt (A : ℝ) (B : ℕ) (x : Data s) (p : Option (Chain s))
    (T : ℝ) (a : Option (Branch s)) (V : Observable) (f : Branch s → Observable) : Observable :=
  view V p T x a * ∏ j ∈ children A B x univ a,
    f j ∘ StatisticalMechanics.shift (atLayer T x a j)

include hv hl hν h g in
theorem fold_load (a : Option (Branch s)) {f : Branch s → I → Observable} {C : Branch s → ℝ}
    (hf : ∀ j ∈ children A B x univ a, Load ν (box (exitAt R T B x j)) v (f j)
      (under A B x p j) (C j)) :
    Load ν (domain O p T x a ∪ (⋃ j ∈ children A B x univ a, patch R T B x a j))
      v (fun t => foldAt A B x p T a (v t) (fun j => f j t)) (carries A B x p a)
      (∏ j ∈ children A B x univ a, C j) := by
  have hp := Load.prod (children A B x univ a) (boxes_apart h a)
    (F := fun j t => f j t ∘ StatisticalMechanics.shift (atLayer T x a j))
    (H := under A B x p) (C := C) (v := v)
    (fun j hj => (hf j hj).anywhere hν _) (fun _ hi _ hj => sole h hi hj)
  have hh := (local_load hν hv hl x p a).mul hp (boxes_clear h g a) (no_double h)
  rw [path_split h,one_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
