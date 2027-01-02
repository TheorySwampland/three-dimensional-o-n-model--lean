module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Trim

/-! At each coarse site keep the reported letter. The full central readout may use all descendants of that site. -/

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

def ringLetters (L : Layout m) (b : U → B) (h : ℕ) (S : Finset Site) (x : L.State B U) :=
  S.restrict (b ∘ L.atom h x)

theorem letters_eq : ringLetters L b h T x = ringLetters L b h T y ↔
    ∀ j ∈ T, b (L.atom h x j) = b (L.atom h y j) := by
  constructor
  · exact fun e j hj => congrFun e ⟨j,hj⟩
  exact fun he => funext fun j => he j j.property

def branches (L : Layout m) (h : ℕ) (O : Finset Site) (j : Site) (x y : L.State B U) :=
  ∀ _ : j ∈ O, ∀ hj : (h,j) ∈ L.nodes, ∀ k,
    Below L (.inr ⟨(h,j),hj⟩) k → x k = y k

def ports (L : Layout m) (b : U → B) (h : ℕ) (O : Finset Site) : Ports (L.State B U) where
  all := branches L h O
  visible j x y := b (L.atom h x j) = b (L.atom h y j)
  kept j x y := b (L.atom h x j) = b (L.atom h y j)

def bare (n : ℕ) : Mask n := ⟨none,∅⟩

theorem visible {j : Site} (hj : (h,j) ∈ L.nodes) :
    selectedPrefix b s (bare s.length) ⟨(h,j),hj⟩ x y ↔
      b (L.atom h x j) = b (L.atom h y j) := by
  rw [L.atom_eq x hj,L.atom_eq y hj]
  exact ⟨fun hv => hv.1,fun he => ⟨he,fun _ ht => by
    obtain ⟨_,hh,_⟩ := ht
    cases hh⟩⟩

def target (s : List (Stage (Word B m × U))) (b : U → B)
    (root : ∀ j ∈ O, (h,j) ∈ L.nodes) :
    Target L b s h O (ports L b h O) where
  mask := bare _
  root := root
  visible _ _ _ hj := (visible (root _ hj)).mpr
  kept _ _ _ hj := (visible (root _ hj)).mp
  inner _ _ _ _ hv _ _ := hv
  outer _ _ _ _ hn hj := (hn hj).elim

theorem outer (root : ∀ j ∈ O, (h,j) ∈ L.nodes) :
    (target s b root).Outer := fun _ _ _ _ hn hj => (hn hj).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
