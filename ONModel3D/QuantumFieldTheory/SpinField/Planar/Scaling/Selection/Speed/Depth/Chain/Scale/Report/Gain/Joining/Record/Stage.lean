module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Account

/-! Probabilities of complete records at a disclosure stage. The
coarse reports remain present for every mask, including after a change
of the private law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter Finset Reference
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical Topology

namespace History

variable {X Y F C U A : Type} {V : Finset Site}

/-- Each stage retains the entire record already disclosed. -/
structure Stage (X : Type) where
  before : X → X → Prop
  read : X → X → Prop
  old : Equivalence before
  now : Equivalence read

def Stage.pull (s : Stage X) (f : Y → X) : Stage Y where
  before x y := s.before (f x) (f y)
  read x y := s.read (f x) (f y)
  old := ⟨fun x => s.old.refl (f x),fun h => s.old.symm h,fun h g => s.old.trans h g⟩
  now := ⟨fun x => s.now.refl (f x),fun h => s.now.symm h,fun h g => s.now.trans h g⟩

def first (F U : Type) : Stage (F × U) where
  before x y := x.2 = y.2
  read x y := x.1 = y.1
  old := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  now := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def Stage.agree (s : Stage X) (S : Finset Site) (x y : ↥V → X) : Prop :=
  ∀ i, s.before (x i) (y i) ∧ (i.val ∈ S → s.read (x i) (y i))

theorem Stage.self (s : Stage X) (S : Finset Site) (x : ↥V → X) : s.agree S x x :=
  fun i => ⟨s.old.refl (x i),fun _ => s.now.refl (x i)⟩

variable [Fintype X] [Fintype Y]

def Stage.prob (s : Stage X) (p : Law (↥V → X)) (x : ↥V → X) (S : Finset Site) :=
  p.mean fun y => if s.agree S y x then 1 else 0

theorem Stage.pos (s : Stage X) (p : Law (↥V → X)) (x : ↥V → X) (S : Finset Site) :
    0 < s.prob p x S := by
  simp only [prob,Law.mean]
  refine sum_pos' (fun y _ => mul_nonneg (p.positive y).le ?_) ⟨x,mem_univ _,?_⟩
  · split <;> simp
  rw [ite_eq_left (s.self S x),mul_one]
  exact p.positive _

theorem Stage.image {p : Law (↥V → X)} {q : Law (↥V → Y)} {f : X → Y}
    (h : Image p q (fun z => f ∘ z)) (s : Stage Y) (x : ↥V → X) (S : Finset Site) :
    (s.pull f).prob p x S = s.prob q (f ∘ x) S :=
  h.mean (fun y => if s.agree S y (f ∘ x) then 1 else 0)

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
