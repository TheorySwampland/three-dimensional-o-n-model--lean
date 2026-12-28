module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Tail.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Lattice

/-! # Representatives of the two FK partitions in the ambient volume -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

open Stress.Fixed.Gap.Arm.Tail (Stage)
open Uncolored (lift)

/-- A component meeting U is named by its source representative.
Other components keep one arbitrary point of the component. -/
def root (U : Finset Site) {A : Finset Site} (ω : BondState A) (i : Fin 2) (x : Site) :=
  if ∃ y ∈ U, connected ω i x y then Tail.rep U ω i x else Stage.pick (connected ω i x)

theorem root_at (hx : x ∈ U) : root U ω i x = Tail.rep U ω i x :=
  ite_eq_left ⟨x,hx,Band.refl ..⟩

theorem root_link (U : Finset Site) (ω : BondState A) (i : Fin 2) (x : Site) :
    connected ω i x (root U ω i x) := by
  unfold root
  split
  · rename_i h
    obtain ⟨y,hy,he⟩ := h
    rw [Tail.rep_eq he]
    exact Band.trans he (Tail.rep_mem hy).2
  have h : ∃ y, connected ω i x y := ⟨x,Band.refl ..⟩
  rw [Stage.pick,dite_eq_left h]
  exact h.choose_spec

theorem root_eq (h : connected ω i x y) : root U ω i x = root U ω i y := by
  have he : connected ω i x = connected ω i y :=
    funext fun _ => propext ⟨fun hv => Band.trans (Band.symm h) hv,Band.trans h⟩
  rw [root,root,Tail.rep_eq h,he]

theorem root_mem (U : Finset Site) (ω : BondState A) (i : Fin 2) (hx : x ∈ A) :
    root U ω i x ∈ A := by
  refine (Band.preserve (P := (· ∈ A)) ?_ (root_link U ω i x)).mp hx
  intro e _
  obtain ⟨h₀,h₁⟩ := XY.Current.mem_internal.mp e.property
  exact iff_of_true h₀ h₁

variable (o : ↥Ω)

def q (U : Finset Site) {A : Finset Site} (ω : BondState A) (i : Fin 2) : ↥Ω → ↥Ω :=
  lift o (root U ω i)

def labels (U : Finset Site) {A : Finset Site} (ω : BondState A) (i : Fin 2)
    (S : Finset Site) := (region Ω S).image (q o U ω i)

def key (Ω U B : Finset Site) {A : Finset Site} (ω : BondState A) (i : Fin 2) :=
  region Ω (Tail.active U B ω i)

theorem q_val (ha : A ⊆ Ω) (j : ↥Ω) (hj : j ∈ region Ω A) :
    (q o U ω i j).val = root U ω i j.val :=
  Uncolored.index_val o (ha (root_mem U ω i (mem_region.mp hj)))

theorem maps (ha : A ⊆ Ω) (U : Finset Site) (ω : BondState A) (i : Fin 2)
    (j : ↥Ω) (hj : j ∈ region Ω A) : q o U ω i j ∈ region Ω A := by
  rw [mem_region,q_val o ha j hj]
  exact root_mem U ω i (mem_region.mp hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
