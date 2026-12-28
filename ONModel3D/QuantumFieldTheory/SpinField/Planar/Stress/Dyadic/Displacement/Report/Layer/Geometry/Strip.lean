module

public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Prefixes of an oriented rectangular strip of true lattice sites
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open StatisticalMechanics (move mem_move)

/-- The first slice has signed height `outer`. Each successive slice
has the same rectangular cross-section, with both side lengths between
r and 6r lattice sites. -/
structure Strip (r : ℕ) where
  axis : Fin 3
  positive : Bool
  outer : ℤ
  lo : Site
  hi : Site
  size : ∀ j, j ≠ axis →
    (r : ℤ) ≤ hi j - lo j + 1 ∧ hi j - lo j + 1 ≤ 6*r

namespace Strip

variable {r : ℕ} (d : Strip r)

def height (x : Site) : ℤ :=
  if d.positive then x d.axis else -x d.axis

def D (n : ℕ) : Finset Site :=
  Fintype.piFinset fun j =>
    if j = d.axis then
      if d.positive then Finset.Icc (d.outer - n + 1) d.outer
      else Finset.Icc (-d.outer) (-d.outer + n - 1)
    else Finset.Icc (d.lo j) (d.hi j)

theorem mem {x : Site} {n : ℕ} :
    x ∈ d.D n ↔ d.outer - n < d.height x ∧ d.height x ≤ d.outer ∧
      ∀ j, j ≠ d.axis → d.lo j ≤ x j ∧ x j ≤ d.hi j := by
  rw [D, Fintype.mem_piFinset]
  constructor
  · intro h
    have ha := h d.axis
    have hu : d.outer - n < d.height x ∧ d.height x ≤ d.outer := by
      cases he : d.positive <;> simp only [he,ite_true,Bool.false_eq_true,ite_false,
        Finset.mem_Icc,height] at ha ⊢ <;> omega
    refine ⟨hu.1,hu.2,fun j hj => ?_⟩
    simpa only [ite_eq_right hj,Finset.mem_Icc] using h j
  · rintro ⟨h₁,h₂,h₃⟩ j
    by_cases hj : j = d.axis
    · subst j
      cases he : d.positive <;> simp only [he,ite_true,Bool.false_eq_true,ite_false,
        Finset.mem_Icc,height] at h₁ h₂ ⊢ <;> omega
    · simpa only [ite_eq_right hj,Finset.mem_Icc] using h₃ j hj

theorem mono : Monotone d.D := by
  intro a b hab x hx
  rw [d.mem] at hx ⊢
  exact ⟨by omega,hx.2⟩

theorem band {a n : ℕ} {x : Site} :
    x ∈ d.D (a+n) \ d.D a ↔
      d.outer - a - n < d.height x ∧ d.height x ≤ d.outer - a ∧
      ∀ j, j ≠ d.axis → d.lo j ≤ x j ∧ x j ≤ d.hi j := by
  rw [Finset.mem_sdiff,d.mem,d.mem]
  constructor
  · rintro ⟨⟨hd,hu,hx⟩,hn⟩
    exact ⟨by omega, le_of_not_gt (fun h => hn ⟨h,hu,hx⟩), hx⟩
  · rintro ⟨hd,hu,hx⟩
    exact ⟨⟨by omega,by omega,hx⟩,fun h => (not_lt_of_ge hu) h.1⟩

theorem slide (a n : ℕ) :
    ∃ v : Site, d.D (a+n) \ d.D a = move v (d.D n) := by
  let v : Site := Pi.single d.axis (if d.positive then -(a : ℤ) else a)
  refine ⟨v,?_⟩
  ext x
  obtain ⟨y,rfl⟩ : ∃ y : Site, v + y = x := ⟨x-v,add_sub_cancel ..⟩
  have he : d.height (v+y) = d.height y - a := by
    cases h : d.positive <;> simp [height,h, v] <;> omega
  have ht (j : Fin 3) (hj : j ≠ d.axis) : (v+y) j = y j := by
    simp [v,hj]
  rw [mem_move,d.band,d.mem,he]
  refine and_congr (by omega) (and_congr (by omega) ?_)
  exact forall_congr' fun j => forall_congr' fun hj => by rw [ht j hj]

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
