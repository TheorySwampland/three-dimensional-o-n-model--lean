module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Letters
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Territory

/-! Read a fine annulus as a central test of its coarser surrounding ring. The restriction contains only the mandatory letters at the coarse level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset MeasureTheory StatisticalMechanics
open Frontier (Bounded)
open Frontier.Letter.Physical (extract)
open Layer (Below Mask Target selectedPrefix)
open Experiment (Layout)
open Recovery.Letter (Word)
open History (Stage)
open scoped Classical

variable {B U : Type} [Nonempty U] {m h i : ℕ}
    {L : Layout m} {b : U → B} {s : List (Stage (Word B m × U))}
    {I O T : Finset Site} {x y : L.State B U}

def Under (L : Layout m) (i h : ℕ) (T I : Finset Site) :=
  ∀ z ∈ T, ∀ hz : (i,z) ∈ L.nodes,
    ∃ j ∈ I, ∃ hj : (h,j) ∈ L.nodes,
      Below L (.inr ⟨(h,j),hj⟩) (.inr ⟨(i,z),hz⟩)

variable {f : (Site → B) → ℝ}

theorem read_test (ho : I ⊆ O) (hT : Under L i h T I)
    (hf : DependsOn f (T : Set Site)) :
    (ports L b h O).Test I O (ringLetters L b h (O \ I))
      (fun x => f (b ∘ L.atom i x)) id := by
  refine ⟨?_,fun _ _ h => letters_eq.mp h,fun _ _ _ => letters_eq.mpr,
    fun _ _ h _ => h⟩
  intro x y he
  apply hf
  intro z hz
  change b (L.atom i x z) = b (L.atom i y z)
  by_cases hy : (i,z) ∈ L.nodes
  · obtain ⟨j,hj,ht,hb⟩ := hT z hz hy
    rw [L.atom_eq x hy,L.atom_eq y hy]
    exact congrArg b (he j hj (ho hj) ht _ hb)
  simp only [Layout.atom,dite_eq_right hy]

omit [Nonempty U] in
theorem under_of_pixels {ℓ : ℕ} (hl : Shield.Lattice.Regular L) (hi : i ≤ h)
    (hO : ∀ j ∈ I, (h,j) ∈ L.nodes)
    (hp : ∀ z ∈ T, ∀ hz : (i,z) ∈ L.nodes, ∃ j, ∃ hj : j ∈ I,
      L.position ℓ (.inr ⟨(i,z),hz⟩) ∈
        L.pixels ℓ (.inr ⟨(h,j),hO j hj⟩)) :
    Under L i h T I := by
  intro z hz he
  obtain ⟨j,hj,hu⟩ := hp z hz he
  refine ⟨j,hj,hO j hj,Shield.Lattice.below_of_pixel hl hu
    (Shield.Lattice.position_mem ..) ?_⟩
  exact Nat.succ_le_succ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
