module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Fence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Shadows

/-! Split the history at the layer of letters used by the
microscopic prices. All prices are functions of this layer, and
every coarser stopped vector can be read after it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Recovery.Letter (Word)
open Experiment (PricesAt)

namespace Physical.Cut

variable {m k : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    {A : Finset L.Index} {B U : Type} {b : U → B}

def plane (L : Experiment.Layout m) (k : ℕ) :=
  univ.filter fun i => L.level i = k+1

def later (L : Experiment.Layout m) (k : ℕ) :=
  univ.filter fun i => k+1 < L.level i

theorem split (L : Experiment.Layout m) (k : ℕ) :
    Partition (plane L k) (earlier L k) (later L k) where
  closed := earlier_closed L k
  stops := fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.le⟩
  apart := disjoint_left.mpr fun _ he hl => not_lt.mpr (mem_filter.mp he).2 (mem_filter.mp hl).2
  parents _ hx := (Nat.not_lt_zero _) (mem_filter.mp hx).2
  children z hz d := by
    have hl := (mem_filter.mp hz).2
    have hh := daughter_level z d
    rcases le_or_gt (L.level (daughter L z d)) (k+1) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem above {x y : L.State B U}
    (ha : ∀ i ∈ A, k+1 ≤ L.level i)
    (he : stopped (plane L k) b x = stopped (plane L k) b y)
    (hl : ∀ i ∈ later L k, x i = y i) : stopped A b x = stopped A b y := by
  funext i
  rcases (ha i i.property).eq_or_lt with h|h
  · exact congrFun he ⟨_,mem_filter.mpr ⟨mem_univ _,h.symm⟩⟩
  exact common (hl _ (mem_filter.mpr ⟨mem_univ _,h⟩))

def wordAt (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (x : ↥(plane L k) → B) (z : ↥Z) : Word B m :=
  fun d => x ⟨.inr ⟨(k,L.down k z.val d),L.closed k _ (hz _ z.property) d⟩,
    mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem wordAt_eq [Nonempty U] (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (x : L.State B U) (z : ↥Z) :
    wordAt hz (stopped (plane L k) b x) z = L.word b k x z.val :=
  funext fun d => congrArg b (L.atom_eq x (L.closed k _ (hz _ z.property) d)).symm

def onPlane (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (x : ↥(plane L k) → B) := ∏ z, p.factor z (wordAt hz x z)

theorem onPlane_eq [Nonempty U] (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (x : L.State B U) :
    onPlane p hz (stopped (plane L k) b x) = p.value (L.word b k x) :=
  prod_congr rfl fun z _ => congrArg _ (wordAt_eq hz x z)

end Physical.Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
