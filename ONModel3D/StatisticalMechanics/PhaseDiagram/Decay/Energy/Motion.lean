module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Gain

/-! Signed permutations of the coordinates. The largest coordinate and one step
are moved to the first two places, as in summable/laplacian.md, choice of the
largest coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step)
open Radial (rad)

/-- Invariance under the symmetries of the cube. -/
structure Cubic (F : Site → ℝ) : Prop where
  flip : ∀ (i : Fin 3) x, F (Function.update x i (-x i)) = F x
  perm : ∀ (e : Equiv.Perm (Fin 3)) x, F (x ∘ e) = F x

variable {F : Site → ℝ} {w : ℕ → ℝ}

/-- A signed permutation of the coordinates. -/
def motion (e : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (x : Site) : Site := fun k => ε k * x (e k)

theorem motion_add (e : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (x y : Site) :
    motion e ε (x+y) = motion e ε x + motion e ε y := by
  funext k
  simp [motion,mul_add]

theorem Cubic.motion (h : Cubic F) (e : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ}
    (hε : ∀ k, ε k = 1 ∨ ε k = -1) (x : Site) : F (motion e ε x) = F x := by
  have hu (i : Fin 3) (y : Site) : F (Function.update y i (ε i * y i)) = F y := by
    rcases hε i with h1 | h1
    · rw [h1,one_mul,Function.update_eq_self]
    · rw [h1,neg_one_mul,h.flip]
  refine Eq.trans ?_ ((hu 2 _).trans ((hu 1 _).trans ((hu 0 (x ∘ e)).trans (h.perm e x))))
  congr 1
  funext k
  fin_cases k <;> simp [Energy.motion]

theorem Cubic.turn (h : Cubic F) (v : Side) (x : Site) : F (v.turn x) = F x := by
  cases v
  · rw [← h.motion (Equiv.refl _) (ε := ![1,-1,-1]) (by intro k; fin_cases k <;> simp) x]
    congr 1
    funext k
    fin_cases k <;> simp [Side.turn,Energy.motion]
  · rw [← h.motion (Equiv.swap 0 1) (ε := ![1,1,-1]) (by intro k; fin_cases k <;> simp) x]
    congr 1
    funext k
    fin_cases k <;> simp [Side.turn,Energy.motion,Equiv.swap_apply_of_ne_of_ne]

theorem exists_rad (x : Site) : ∃ a, (x a).natAbs = rad x := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => (x k).natAbs
  exact ⟨a,ha.symm⟩

theorem le_rad (x : Site) (a : Fin 3) : (x a).natAbs ≤ rad x :=
  Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ a)

private theorem exists_perm : ∀ a k : Fin 3, ∃ e : Equiv.Perm (Fin 3),
    e 0 = a ∧ (k = a ∨ e 1 = k) := by decide

private theorem exists_sign (z : ℤ) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε * z = z.natAbs := by
  rcases le_total 0 z with h | h
  · exact ⟨1,.inl rfl,by omega⟩
  · exact ⟨-1,.inr rfl,by omega⟩

/-- Move the largest coordinate to the first place and a given step to the
first or to the second one, with nonnegative values there. -/
theorem exists_motion (x : Site) (k : Fin 3) : ∃ e ε, (∀ k, ε k = 1 ∨ ε k = -1) ∧
    motion e ε x 0 = rad x ∧ 0 ≤ motion e ε x 1 ∧
    ((motion e ε (step k) = step 0 ∨ motion e ε (step k) = -step 0) ∨
      motion e ε (step k) = step 1 ∨ motion e ε (step k) = -step 1) := by
  obtain ⟨a,ha⟩ := exists_rad x
  obtain ⟨e,h0,h1⟩ := exists_perm a k
  obtain ⟨ε0,hε0,hx0⟩ := exists_sign (x (e 0))
  obtain ⟨ε1,hε1,hx1⟩ := exists_sign (x (e 1))
  refine ⟨e,![ε0,ε1,1],?_,?_,?_,?_⟩
  · intro k
    fin_cases k <;> simp [hε0,hε1]
  · simp only [motion,Matrix.cons_val_zero]
    rw [hx0,h0,ha]
  · change 0 ≤ ε1 * x (e 1)
    rw [hx1]
    exact Int.natCast_nonneg _
  · have hs (b : Fin 3) (hb : e b = k) (hc : ∀ c, c ≠ b → e c ≠ k) :
        motion e ![ε0,ε1,1] (step k) = Pi.single b (![ε0,ε1,1] b) := by
      funext c
      by_cases h : c = b
      · subst h
        simp [motion,step,hb]
      · rw [Pi.single_eq_of_ne h]
        simp [motion,step,hc c h]
    rcases h1 with h1 | h1
    · left
      rw [hs 0 (h0.trans h1.symm) fun c hc h => hc (e.injective (h.trans (h1.trans h0.symm)))]
      rcases hε0 with h | h
      · exact .inl (by simp [h,step])
      · exact .inr (by simp [h,step,Pi.single_neg])
    · right
      rw [hs 1 h1 fun c hc h => hc (e.injective (h.trans h1.symm))]
      rcases hε1 with h | h
      · exact .inl (by simp [h,step])
      · exact .inr (by simp [h,step,Pi.single_neg])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
