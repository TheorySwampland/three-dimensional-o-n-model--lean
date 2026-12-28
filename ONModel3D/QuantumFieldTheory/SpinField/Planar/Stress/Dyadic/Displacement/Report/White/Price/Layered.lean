module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Alternating strips of the white report

The sites are split before adjoining the two spin components. A stage
with the wrong parity simply inserts the empty set. Consecutive nonempty
stages then have a full strip between them.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def Layered (r n : ℕ) (X : Finset Site) : Prop :=
  ∃ P : ℕ → Finset Site, P 0 = ∅ ∧ P (12*n+1) = X ∧
    ∀ j : ℕ, j < 12*n+1 → ∃ (a : ℤ) (E : Finset Site),
      P (j+1) = P j ∪ E ∧ Disjoint (P j) E ∧ E ⊆ band r ∧
      (∀ x ∈ P j, x 0 ≤ a) ∧
      (∀ x ∈ E, ((r/n:ℕ):ℤ) ≤ x 0-a ∧ x 0-a ≤ 2*((r/n:ℕ):ℤ))

namespace Layered

variable {r b n : ℕ} {x : Site} {X : Finset Site}

def level (r b : ℕ) (x : Site) : ℕ := (x 0 + 3*(r:ℤ)).toNat / b

theorem range (hx : x ∈ band r) : -(3*(r:ℤ)) ≤ x 0 ∧ x 0 ≤ 3*(r:ℤ) := by
  have h := (box_mem_iff _ _).mp (Finset.mem_sdiff.mp hx).1 0
  omega

theorem bounds (hb : 1 ≤ b) (hx : x ∈ band r) :
    ((level r b x * b : ℕ) : ℤ) ≤ x 0 + 3*(r:ℤ) ∧
    x 0 + 3*(r:ℤ) < ((level r b x * b : ℕ) : ℤ) + b := by
  let t := (x 0 + 3*(r:ℤ)).toNat
  have h := Nat.mod_add_div t b
  rw [Nat.mul_comm b] at h
  have ht := Nat.mod_lt t (by omega : 0 < b)
  have hu : (t:ℤ) = x 0 + 3*(r:ℤ) := Int.toNat_of_nonneg (by have := range hx; omega)
  have he : level r b x = t/b := rfl
  rw [he]
  omega

theorem last (hn : 2 ≤ n) (hr : n ≤ r) (hx : x ∈ band r) :
    level r (r/n) x < 12*n+1 := by
  obtain ⟨hb,_,_,hc⟩ := floor_geometry hn hr
  have hm := Nat.mul_le_mul_left 6 hc
  have ht : 6*r ≤ 12*n*(r/n) := hm.trans_eq (by ring)
  have hx' := range hx
  rw [level, Nat.div_lt_iff_lt_mul (by omega : 0 < r/n), Nat.add_mul, Nat.one_mul]
  omega

theorem gap (hb : 1 ≤ b) (hx : x ∈ band r) {j : ℕ}
    (hj : level r b x + 2 ≤ j) :
    x 0 ≤ ((j*b : ℕ) : ℤ) - 3*(r:ℤ) - b := by
  have hu := (bounds hb hx).2
  have hv := Nat.mul_le_mul_right b hj
  rw [Nat.add_mul] at hv
  omega

theorem slice (hb : 1 ≤ b) (hx : x ∈ band r) {j : ℕ} (hj : level r b x = j) :
    (b:ℤ) ≤ x 0 - (((j*b : ℕ) : ℤ) - 3*(r:ℤ) - b) ∧
    x 0 - (((j*b : ℕ) : ℤ) - 3*(r:ℤ) - b) ≤ 2*(b:ℤ) := by
  have hu := bounds hb hx
  rw [hj] at hu
  omega

theorem of_parity (hn : 2 ≤ n) (hr : n ≤ r) (hx : X ⊆ band r)
    (hp : ∀ x ∈ X, ∀ y ∈ X, level r (r/n) x % 2 = level r (r/n) y % 2) :
    Layered r n X := by
  let L := level r (r/n)
  let P (j : ℕ) := X.filter fun x => L x < j
  refine ⟨P, by simp [P], Finset.filter_true_of_mem (fun x h => last hn hr (hx h)), ?_⟩
  intro j _
  let E := X.filter fun x => L x = j
  have hs : P (j+1) = P j ∪ E := by
    ext x
    simp only [P,E, Finset.mem_filter, Finset.mem_union, Nat.lt_succ_iff,
      le_iff_lt_or_eq, and_or_left]
  have hd : Disjoint (P j) E := by
    refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
    exact (Finset.mem_filter.mp h₁).2.ne (Finset.mem_filter.mp h₂).2
  have he : E ⊆ band r := (Finset.filter_subset _ _).trans hx
  rcases E.eq_empty_or_nonempty with h|⟨y,hy⟩
  · refine ⟨3*(r:ℤ), E, hs, hd, he, fun x h' => (range (hx (Finset.mem_filter.mp h').1)).2,
      by simp [h]⟩
  have hb := (floor_geometry hn hr).1
  refine ⟨((j*(r/n) : ℕ) : ℤ) - 3*(r:ℤ) - ((r/n:ℕ):ℤ), E, hs, hd, he, ?_,
    fun x h => slice hb (he h) (Finset.mem_filter.mp h).2⟩
  intro x h
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hy
  have ht := hp x h₁ y h₃
  refine gap hb (hx h₁) ?_
  change L x % 2 = L y % 2 at ht
  change L x + 2 ≤ j
  omega

end Layered

theorem layers {r n : ℕ} (hn : 2 ≤ n) (hr : n ≤ r) :
    ∃ X : Finset Site, X ⊆ band r ∧ Layered r n X ∧ Layered r n (band r \ X) := by
  let L := Layered.level r (r/n)
  let X := (band r).filter fun x => L x % 2 = 0
  have hx : X ⊆ band r := Finset.filter_subset _ _
  refine ⟨X, hx, Layered.of_parity hn hr hx ?_, Layered.of_parity hn hr Finset.sdiff_subset ?_⟩
  · exact fun _ h _ k => (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp k).2.symm
  · have hh (x : Site) (h : x ∈ band r \ X) : L x % 2 = 1 := by
      have h₁ := Finset.mem_sdiff.mp h
      have h₂ : L x % 2 ≠ 0 := fun he => h₁.2 (Finset.mem_filter.mpr ⟨h₁.1,he⟩)
      omega
    exact fun _ h _ k => (hh _ h).trans (hh _ k).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
