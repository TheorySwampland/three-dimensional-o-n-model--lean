module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Decay

/-! The three positive bond directions and the external field as edges of one wiring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open PhaseDiagram
open Scalar (cells Separated)
open Stiffness.Frozen (Wiring)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] {p : Site →+ T} {x y : T}
  {r R k : ℕ} {c u v : Site} {C B : Finset Site} {A : Finset (Finset Site)}
  {β δ : ℝ}

abbrev Edge (T : Type) := (T × Fin 3) ⊕ T

def wire (p : Site →+ T) : Wiring T (Edge T) where
  fst := Sum.elim (fun z => some z.1) some
  snd := Sum.elim (fun z => some (z.1 + p (Pi.single z.2 1))) (fun _ => none)

def place (x : T) (p : Site →+ T) (z : Site) : T := x + p z

def edge (x : T) (p : Site →+ T) (e : LatticeBond) : Edge T :=
  Sum.inl (place x p e.1,e.2)

theorem place_step (x : T) (p : Site →+ T) (u : Site) (i : Fin 3) :
    place x p (u + Pi.single i 1) = place x p u + p (Pi.single i 1) := by
  rw [place, place, map_add, add_assoc]

theorem fst_edge (x : T) (p : Site →+ T) (e : LatticeBond) :
    (wire p).fst (edge x p e) = some (place x p e.1) := rfl

theorem snd_edge (x : T) (p : Site →+ T) (e : LatticeBond) :
    (wire p).snd (edge x p e) = some (place x p (target e)) := by
  rw [target, place_step]
  rfl

def strength (β : ℝ) (p : Site →+ T) (a g : T → ℝ) : Edge T → ℝ
  | .inl (z,i) => β * (a z * a (z + p (Pi.single i 1)))
  | .inr z => g z * a z

theorem strength_nonneg (hβ : 0 ≤ β) (p : Site →+ T) {a g : T → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i) : ∀ e, 0 ≤ strength β p a g e := by
  rintro (⟨z,i⟩ | z)
  · exact mul_nonneg hβ (mul_nonneg (ha _) (ha _))
  exact mul_nonneg (hg _) (ha _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
end
