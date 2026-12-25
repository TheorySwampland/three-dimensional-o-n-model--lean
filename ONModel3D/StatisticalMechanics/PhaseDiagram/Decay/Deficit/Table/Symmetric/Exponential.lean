module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Exponential
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Finset.Preimage

/-! The derivative tables of the exponential of a form of a fixed degree are
symmetrized tensor powers, non-gaussianity/slow/stitch.md (9), the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor Partition Partition.Series

variable {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {V : Type}

/-- A series read on the images of an embedding. -/
def pull {K : Type} (f : ι' ↪ ι) (κ : Series ι K) : Series ι' K := fun C => κ (C.map f)

omit [DecidableEq ι] [DecidableEq ι'] in
theorem pull_apply {K : Type} (f : ι' ↪ ι) (κ : Series ι K) (C : Finset ι') :
    pull f κ C = κ (C.map f) := rfl

/-- The exponential is natural in the slots. -/
theorem expo_map {K : Type} [CommRing K] (f : ι' ↪ ι) (κ : Series ι K) (B : Finset ι') :
    expo κ (B.map f) = expo (pull f κ) B := by
  refine congrFun (eq_expo (κ := pull f κ) (F := pull f (expo κ)) ?_ ?_) B
  · rw [pull_apply, map_empty, expo_empty]
  · intro a B h
    have h' : f a ∉ B.map f := by simpa using h
    rw [pull_apply, map_insert, expo_insert κ h', Series.mul_apply, Series.mul_apply]
    symm
    refine sum_bij (fun S _ => S.map f) (fun S hS => ?_) (fun S _ S' _ e => map_injective f e)
      (fun S hS => ?_) fun S hS => ?_
    · exact mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hS))
    · obtain ⟨u, hu, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hS)
      exact ⟨u, mem_powerset.2 hu, rfl⟩
    · have n : a ∉ S := fun k => h (mem_powerset.1 hS k)
      rw [slot_apply _ n, slot_apply _ (by simpa using n), pull_apply, pull_apply, map_insert,
        map_sdiff]

/-- A table with `r` slots read on the sets with `r` elements. -/
def layerAt (r : ℕ) (A : (Fin r → V) → ℝ) (x : ι → V) (C : Finset ι) : ℝ :=
  if h : #C = r then A fun k => x ((C.equivFinOfCardEq h).symm k) else 0

/-- The series with one form of degree `r`. -/
def layer (r : ℕ) (A : (Fin r → V) → ℝ) (x : ι → V) : Series ι ℝ := layerAt r A x

theorem expo_layer_sum (r : ℕ) (A : (Fin r → V) → ℝ) (x : ι → V) (B : Finset ι) :
    expo (layer r A x) B = ∑ π : Finpartition B, ∏ C ∈ π.parts, layerAt r A x C := rfl

theorem layer_eq {r : ℕ} {A : (Fin r → V) → ℝ} (hs : IsSymmetric A) (x : ι → V) {C : Finset ι}
    {u : Fin r → ι} (hu : Function.Injective u) (hC : univ.image u = C) :
    layerAt r A x C = A fun k => x (u k) := by
  have h : #C = r := by rw [← hC, card_image_of_injective _ hu, card_univ, Fintype.card_fin]
  rw [layerAt, dite_eq_left h]
  have m (k) : u k ∈ C := hC ▸ mem_image_of_mem u (mem_univ k)
  let π : Fin r → Fin r := fun k => C.equivFinOfCardEq h ⟨u k, m k⟩
  have hπ : Function.Injective π := fun a b e =>
    hu (congrArg Subtype.val ((C.equivFinOfCardEq h).injective e))
  rw [← hs (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπ))]
  congr 1
  ext k
  simp [π]

omit [DecidableEq ι'] in
theorem layer_map {r : ℕ} {A : (Fin r → V) → ℝ} (hs : IsSymmetric A) (f : ι' ↪ ι) (x : ι → V)
    (C : Finset ι') : layerAt r A x (C.map f) = layerAt r A (fun i => x (f i)) C := by
  by_cases h : #C = r
  · rw [layer_eq hs x (u := fun k => f ((C.equivFinOfCardEq h).symm k)) ?_ ?_, layerAt, dite_eq_left h]
    · exact f.injective.comp (Subtype.val_injective.comp (Equiv.injective _))
    · ext i
      simp only [mem_image, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨_, ((C.equivFinOfCardEq h).symm k).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨C.equivFinOfCardEq h ⟨j, hj⟩, by simp⟩
  · rw [layerAt, layerAt, dite_eq_right h, dite_eq_right (by simpa using h)]

/-- The indicator of the sets with `r` elements. -/
def uniform (ι : Type) (r : ℕ) : Series ι ℝ := fun C => if #C = r then 1 else 0

omit [DecidableEq ι] in
theorem uniform_apply (r : ℕ) (C : Finset ι) : uniform ι r C = if #C = r then 1 else 0 := rfl

theorem expo_uniform_sum (r : ℕ) (B : Finset ι) : expo (uniform ι r) B =
    ∑ π : Finpartition B, ∏ C ∈ π.parts, if #C = r then (1:ℝ) else 0 := rfl

/-- The number of partitions into sets with `r` elements. -/
theorem expo_uniform {r : ℕ} (hr : 0 < r) (l : ℕ) (B : Finset ι) (hB : #B = l * r) :
    expo (uniform ι r) B = (l.uniformBell r : ℝ) := by
  induction l generalizing B with
  | zero =>
    obtain rfl : B = ∅ := by simpa using hB
    simp [expo_empty, Nat.uniformBell_zero_left]
  | succ l ih =>
    have pos : 0 < #B := by rw [hB]; positivity
    obtain ⟨a, ha⟩ := card_pos.1 pos
    have hB' : #(B.erase a) = l * r + r - 1 := by rw [card_erase_of_mem ha, hB]; ring_nf
    rw [← insert_erase ha, expo_insert _ (notMem_erase a B), Series.mul_apply]
    have e (S) (hS : S ∈ (B.erase a).powerset) :
        slot a (uniform ι r) S * expo (uniform ι r)
          (B.erase a \ S) = if #S = r - 1 then (l.uniformBell r : ℝ) else 0 := by
      have hS := mem_powerset.1 hS
      have n : a ∉ S := fun k => notMem_erase a B (hS k)
      rw [slot_apply _ n, uniform_apply, card_insert_of_notMem n]
      by_cases c : #S = r - 1
      · rw [ite_eq_left (by omega), ite_eq_left c, one_mul, ih]
        rw [card_sdiff_of_subset hS, hB', c]; omega
      · rw [ite_eq_right (by omega), ite_eq_right c, zero_mul]
    rw [sum_congr rfl e, ← sum_filter, sum_const, ← powersetCard_eq_filter, card_powersetCard, hB',
      Nat.uniformBell_succ_left, nsmul_eq_mul, Nat.cast_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
