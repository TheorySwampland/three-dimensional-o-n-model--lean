module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Chord

/-!
# Separation after opening a magnetic pair

The remaining centers retain a fixed margin to the expanded word.
Only distances between two magnetic points can shrink with the widths.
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

def Spaced (δ : ℝ) (y : Config 2 m) : Prop :=
  ∀ i j, i ≠ j → δ ≤ radius (y i - y j)

theorem Spaced.injective (hy : Spaced δ y) (hd : 0 < δ) : Function.Injective y := by
  intro i j he
  by_contra hne
  have h := hy i j hne
  simp [he,radius] at h
  exact hd.not_ge h

theorem Spaced.mono (hy : Spaced δ y) {ε : ℝ} (he : ε ≤ δ) : Spaced ε y :=
  fun i j hij => he.trans (hy i j hij)

theorem radius_rev (p o : Point 2) : radius (p-o) = radius (o-p) := by
  rw [← radius_neg, neg_sub]

theorem Spaced.cons (hy : Spaced δ y) (hp : ∀ i, δ ≤ radius (p - y i)) :
    Spaced δ (Fin.cons p y) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (h rfl).elim
  · rw [Fin.cons_zero, Fin.cons_succ]
    exact hp _
  · rw [Fin.cons_succ, Fin.cons_zero, radius_rev]
    exact hp _
  · rw [Fin.cons_succ, Fin.cons_succ]
    exact hy _ _ (fun he => h (congrArg Fin.succ he))

theorem lower_add (hp : δ + radius v ≤ radius (p - o)) :
    δ ≤ radius (p + v - o) := by
  have h := radius_sub (p-o) (-v)
  rw [radius_neg, show p - o - -v = p + v - o by abel] at h
  linarith

theorem lower_sub (hp : δ + radius v ≤ radius (p - o)) :
    δ ≤ radius (p - v - o) := by
  rw [sub_eq_add_neg p]
  exact lower_add (by rwa [radius_neg])

theorem pair_spaced (hy : Spaced δ y) (ho : ∀ j, δ + t ≤ radius (o - y j))
    (ht : 0 < t) (hδ : δ ≤ t) (u : Index) : Spaced δ (pair t (o,y) u) := by
  have he (j : Fin m) : δ + radius (t • dir u) ≤ radius (o - y j) := by
    rw [radius_face ht]
    exact ho j
  refine (hy.cons (p := o - t • dir u) (fun j => lower_sub (he j))).cons ?_
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, show o + t • dir u - (o - t • dir u) = t • dir u - -(t • dir u)
      by abel, radius_antipodal, radius_face ht]
    linarith
  | succ j =>
    rw [Fin.cons_succ]
    exact lower_add (he j)

structure SpacingData (a δ : ℝ) (x : Config 2 k) (y : Config 2 m) : Prop where
  positive : 0 < δ
  small : δ ≤ a
  centers : Spaced (16*a) x
  points : Spaced δ y
  cross : ∀ i j, 8*a ≤ radius (x i - y j)

theorem cross_pair (ho : 16*a ≤ radius (o-p))
    (hy : ∀ j, 8*a ≤ radius (p - y j)) (ht : 0 < t) (ht' : t ≤ 2*a) (u : Index) :
    ∀ j, 8*a ≤ radius (p - pair t (o,y) u j) := by
  have h : 8*a + radius (t • dir u) ≤ radius (o-p) := by
    rw [radius_face ht]
    linarith
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [radius_rev]
    exact lower_add h
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      rw [radius_rev]
      exact lower_sub h
    | succ i => exact hy i

theorem SpacingData.shrink (hs : SpacingData a δ x y) {ε : ℝ} (hε : 0 < ε)
    (he : ε ≤ δ) : SpacingData a ε x y :=
  ⟨hε,he.trans hs.small,hs.centers,hs.points.mono he,hs.cross⟩

theorem SpacingData.step {x : Config 2 (k+1)} (hs : SpacingData a δ x y)
    (ht : δ ≤ t) (ht' : t ≤ 2*a) (u : Index) :
    SpacingData a δ (Fin.tail x) (pair t (x 0,y) u) := by
  have hpos := hs.positive.trans_le ht
  refine ⟨hs.positive,hs.small,fun i j h => hs.centers i.succ j.succ
    (fun he => h (Fin.succ_injective _ he)), pair_spaced hs.points ?_ hpos ht u,?_⟩
  · intro j
    linarith only [hs.cross 0 j, ht', hs.small, hs.positive]
  · intro i
    exact cross_pair (hs.centers 0 i.succ (Fin.succ_ne_zero i).symm)
      (hs.cross i.succ) hpos ht' u

theorem SpacingData.clear (hs : SpacingData a δ x y) {w : Fin k → ℝ}
    (hw : ∀ i, w i ∈ Set.Ioc 0 (2*a)) : Expansion.Compact.Clear x w y := by
  induction k generalizing m δ with
  | zero => exact hs.points.injective hs.positive
  | succ k ih =>
    rw [Expansion.Compact.Clear]
    intro u
    have he := hs.shrink (lt_min hs.positive (hw 0).1) (min_le_left _ _)
    exact ih (he.step (min_le_right _ _) (hw 0).2 u) (fun i => hw i.succ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
