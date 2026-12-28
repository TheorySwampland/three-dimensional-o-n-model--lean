module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Spacing

/-!
# A fixed separating ball for a distinguished slot
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Fixed.Shell.Visitor (labels points)
open Insertion.Radial (Index color dir coefficient)

variable {k m n : ℕ} {K : Kernel 2} {Δ B t : ℝ}

open Stress.Geometry
open Insertion.Radial (radius_face)
open Fixed.Shell.Plane (radius_sub)

variable {a δ : ℝ} {x : Config 2 k} {y : Config 2 m} {o p v : Point 2}

structure Apart (a : ℝ) (o : Point 2) (x : Config 2 k) (y : Config 2 m) : Prop where
  centers : ∀ i, 16*a ≤ radius (x i - o)
  points : ∀ j, 8*a ≤ radius (o - y j)

theorem Apart.step {x : Config 2 (k+1)} (h : Apart a o x y)
    (ht : 0 < t) (ht' : t ≤ 2*a) (u : Index) :
    Apart a o (Fin.tail x) (pair t (x 0,y) u) :=
  ⟨fun j => h.centers j.succ, cross_pair (h.centers 0) h.points ht ht' u⟩

theorem Apart.insert (h : Apart a o x y) (hs : SpacingData a δ x y)
    (ht : 0 < t) (ht' : t ≤ 2*a) (u : Index) :
    SpacingData a (min δ t) x (pair t (o,y) u) := by
  have he := hs.shrink (lt_min hs.positive ht) (min_le_left _ _)
  refine ⟨he.positive,he.small,he.centers,
    pair_spaced he.points ?_ ht (min_le_right _ _) u,?_⟩
  · intro j
    linarith only [h.points j,he.small,he.positive,ht']
  · intro i
    apply cross_pair _ (hs.cross i) ht ht' u
    rw [radius_rev]
    exact h.centers i

theorem SpacingData.start {x : Config 2 (k+1)} (hs : SpacingData a δ x y) :
    SpacingData a δ (Fin.tail x) y ∧ Apart a (x 0) (Fin.tail x) y :=
  ⟨⟨hs.positive,hs.small,fun i j h => hs.centers i.succ j.succ
    (fun he => h (Fin.succ_injective _ he)), hs.points,fun i => hs.cross i.succ⟩,
    ⟨fun i => hs.centers i.succ 0 (Fin.succ_ne_zero _),hs.cross 0⟩⟩

theorem Apart.exterior (h : Apart a o x y) (ha : 0 < a) :
    ∀ j, 2 ≤ (4*a)⁻¹ * radius (y j - o) := by
  intro j
  rw [radius_rev, le_inv_mul_iff₀ (by positivity : 0 < 4*a)]
  linarith only [h.points j]

theorem Apart.spaced (h : Apart a o x y) (hs : SpacingData a δ x y) :
    ∀ j, δ ≤ radius (y j - o) := by
  intro j
  rw [radius_rev]
  linarith only [h.points j,hs.positive,hs.small]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
