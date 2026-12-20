module

public import ONModel3D.StatisticalMechanics.SingleSite

/-! Geometry of the diamond extension in center-plane/diamond.md, lines 28–36.
The site below a new point has only one bond leaving the previous region. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

def plane (k : Fin 3) : Set Site := {x | x k = 0}

def wedge (k l : Fin 3) (r h : ℕ) : Set Site :=
  plane k ∪ {x : Site | 1 ≤ x k ∧ x k ≤ (h : ℤ) ∧ |x l| + x k ≤ (r : ℤ)}

def cap (k l : Fin 3) (r : ℕ) : Set Site := wedge k l r r

theorem wedge_one (k l : Fin 3) (r : ℕ) :
    wedge k l r 1 = plane k ∪ {x : Site | x k = 1 ∧ |x l| < (r : ℤ)} := by
  ext x
  simp only [wedge, plane, Set.mem_union, Set.mem_ofPred_eq]
  omega

variable {k l : Fin 3} {r h h' : ℕ} {x : Site}

theorem wedge_mono (hh : h ≤ h') : wedge k l r h ⊆ wedge k l r h' := by
  rintro x (hx | ⟨ha, hb, hc⟩)
  · exact .inl hx
  · exact .inr ⟨ha, hb.trans (Int.ofNat_le.mpr hh), hc⟩

private theorem target_coord (e : Site × Fin 3) (d : Fin 3) :
    target e d = e.1 d + if e.2 = d then 1 else 0 := by
  by_cases hd : e.2 = d
  · simp [target, hd]
  · simp [target, hd, Ne.symm hd]

theorem wedge_step (hkl : k ≠ l) (hh : 1 ≤ h)
    (hx : x ∈ wedge k l r (h + 1)) (hn : x ∉ wedge k l r h) :
    ∃ y b, SingleExteriorBond (wedge k l r h) y x b ∧
      y k = (h : ℤ) ∧ |y l| + y k < (r : ℤ) := by
  rcases hx with hx | ⟨ha, hb, hc⟩
  · exact (hn (.inl hx)).elim
  have hx : x k = (h : ℤ) + 1 := by
    have hn' : ¬ x k ≤ (h : ℤ) := fun ht => hn (.inr ⟨ha, ht, hc⟩)
    omega
  let y := x - Pi.single k 1
  have hy : y k = (h : ℤ) := by simp [y, hx]
  have hyl : y l = x l := by simp [y, hkl.symm]
  have hi : |y l| + y k < (r : ℤ) := by rw [hyl, hy]; omega
  have hyin : y ∈ wedge k l r h := .inr ⟨by omega, hy.le, hi.le⟩
  refine ⟨y, (y, k), ⟨hyin, fun he => by rw [he] at hx; omega,
    .inl ⟨rfl, sub_add_cancel _ _⟩, ?_⟩, hy, hi⟩
  intro e he hb'
  have hk := target_coord e k
  have hl := target_coord e l
  have ht := abs_lt.mp (lt_sub_iff_add_lt.mpr hi)
  have near (z : Site) (hz : 0 ≤ z k) (hz' : z k ≤ y k)
      (hu : z l ≤ y l + 1) (hd : y l ≤ z l + 1) : z ∈ wedge k l r h := by
    by_cases hzero : z k = 0
    · exact .inl hzero
    · refine .inr ⟨by omega, hz'.trans_eq hy, ?_⟩
      rw [← le_sub_iff_add_le, abs_le]
      omega
  simp only [mem_incident, Finset.mem_singleton] at he
  rcases he with he | he
  · have hne : e.2 ≠ k := fun H => hb' (Prod.ext he H)
    rw [ite_eq_right hne, he] at hk
    rw [he] at hl ⊢
    refine ⟨hyin, near _ (by omega) (by omega) ?_ ?_⟩ <;> split at hl <;> omega
  · rw [he] at hk hl ⊢
    refine ⟨near _ ?_ ?_ ?_ ?_, hyin⟩
    · split at hk <;> omega
    · split at hk <;> omega
    · split at hl <;> omega
    · split at hl <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
