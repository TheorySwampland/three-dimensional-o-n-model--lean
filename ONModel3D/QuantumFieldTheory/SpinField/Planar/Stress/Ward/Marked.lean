module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Transport

/-! Reduction of an arbitrary marked magnetic slot to the first slot at the
origin. Both the stress kernel and the scalar kernel are transformed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {n : ℕ} {y : Config 2 n} {x : Point 2} {Δ : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}

def singleStress (G : ScalarStressKernel 2 (Fin 2)) (A : Tensor)
    (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2) : ℝ :=
  G (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y)

theorem singleStress_shift (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons x y))
    (A : Tensor) (v : Point 2) :
    singleStress G A l (fun i => y i + v) (x+v) = singleStress G A l y x := by
  have h := (hg.primary _ (Fin.cons (.inr A) (.inl ∘ l)) _ hx).1 1 v 1
    (by simp) one_pos
  have he : (fun i => (Fin.cons x y : Config 2 (n+1)) i + v) = Fin.cons (x+v) (fun i => y i + v) :=
    Fin.comp_cons (fun z => z + v) x y
  have hl : ScalarStressKernel.transform (1 : Tensor) ∘
      (Fin.cons (.inr A) (.inl ∘ l)) = Fin.cons (.inr A) (.inl ∘ l) := by
    funext i
    cases i using Fin.cases <;> simp [ScalarStressKernel.transform]
  simpa only [singleStress, Matrix.one_mulVec, one_smul, he, hl, Real.one_rpow, one_mul] using h

theorem swap_cons {α : Type} (u : α) (f : Fin n → α) (i j : Fin n) :
    (Fin.cons u f) ∘ Equiv.swap i.succ j.succ = Fin.cons u (f ∘ Equiv.swap i j) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [Equiv.swap_apply_def, Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)]
  | succ a =>
    by_cases hi : a = i
    · subst a; simp
    by_cases hj : a = j
    · subst a; simp
    simp [Equiv.swap_apply_def, hi, hj]

theorem singleStress_swap (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons x y))
    (A : Tensor) (i j : Fin n) :
    singleStress G A (l ∘ Equiv.swap i j) (y ∘ Equiv.swap i j) x = singleStress G A l y x := by
  have h := hg.permutation _ (Fin.cons (.inr A) (.inl ∘ l)) _ hx (Equiv.swap i.succ j.succ)
  rw [swap_cons, swap_cons] at h
  exact h

/-- Marked position moved to zero and then dropped from the spectator list. -/
def remove {α : Type} (i : Fin (n+1)) (f : Fin (n+1) → α) : Fin n → α :=
  Fin.tail (f ∘ Equiv.swap 0 i)

theorem permute_mark {α : Type} (i : Fin (n+1)) (f : Fin (n+1) → α) :
    f ∘ Equiv.swap 0 i = Fin.cons (f i) (remove i f) := by
  have h := Fin.cons_self_tail (f ∘ Equiv.swap 0 i)
  simpa only [Function.comp_apply, Equiv.swap_apply_left, remove] using h.symm

def recenter (i : Fin (n+1)) (y : Config 2 (n+1)) : Config 2 n :=
  remove i (fun a => y a - y i)

theorem recenter_eq (i : Fin (n+1)) (y : Config 2 (n+1)) :
    (fun a => y a + -y i) ∘ Equiv.swap 0 i = Fin.cons 0 (recenter i y) := by
  simpa only [sub_eq_add_neg, add_neg_cancel, recenter] using
    permute_mark i (fun a => y a - y i)

theorem recenter_distinct {y : Config 2 (n+1)} (hy : Function.Injective y) (i : Fin (n+1)) :
    Function.Injective (Fin.cons 0 (recenter i y)) := by
  rw [← recenter_eq]
  exact (show Function.Injective (fun a => y a + -y i) from
    fun _ _ h => hy (add_right_cancel h)).comp (Equiv.swap 0 i).injective

theorem recenter_stress (hg : G.IsConformal (fun _ => Δ))
    {y : Config 2 (n+1)} (l : Fin (n+1) → Fin 2) (i : Fin (n+1))
    (hx : Function.Injective (Fin.cons (y i + x) y)) (A : Tensor) :
    singleStress G A l y (y i + x) =
      singleStress G A (Fin.cons (l i) (remove i l)) (Fin.cons 0 (recenter i y)) x := by
  have hxy : Function.Injective (Fin.cons (y i + x + -y i) (fun a => y a + -y i)) := by
    have he : Fin.cons (y i + x + -y i) (fun a => y a + -y i) =
        (fun a => (Fin.cons (y i + x) y : Config 2 (n+2)) a + -y i) :=
      (Fin.comp_cons (fun z => z + -y i) (y i+x) y).symm
    rw [he]
    exact fun _ _ h => hx (add_right_cancel h)
  rw [← singleStress_shift hg l hx A (-y i),
    ← singleStress_swap hg l hxy A 0 i, permute_mark, recenter_eq, add_comm (y i) x,
    add_assoc, add_neg_cancel, add_zero]

theorem recenter_magnetic (hg : G.IsConformal (fun _ => Δ))
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    {y : Config 2 (n+1)} (hy : Function.Injective y)
    (l : Fin (n+1) → Fin 2) (i : Fin (n+1)) :
    K (n+1) (Fin.cons (l i) (remove i l)) (Fin.cons 0 (recenter i y)) = K (n+1) l y := by
  have hv : Function.Injective (fun a => y a + -y i) := fun _ _ h => hy (add_right_cancel h)
  have h := (reindex hg l hv (Equiv.swap 0 i)).trans (shift_spin hg l hy (-y i))
  rw [permute_mark, recenter_eq] at h
  exact (hG _ _ _ (recenter_distinct hy i)).symm.trans (h.trans (hG _ _ _ hy))

theorem stress_eventually {y : Config 2 n} (hy : Function.Injective y)
    (i : Fin n) {u : Point 2} (hu : u ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective (Fin.cons (y i + s • u) y) := by
  have hs : Tendsto (fun s : ℝ => y i + s • u) (𝓝[>] 0) (𝓝 (y i)) := by
    simpa using ((show Continuous (fun s : ℝ => y i + s • u) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have ha (j : Fin n) : ∀ᶠ s in 𝓝[>] (0:ℝ), y i + s • u ≠ y j := by
    by_cases hij : i = j
    · subst j
      filter_upwards [self_mem_nhdsWithin] with s hp
      exact fun he => smul_ne_zero (ne_of_gt hp) hu (add_left_cancel (he.trans (add_zero _).symm))
    exact hs.eventually_ne (hy.ne hij)
  filter_upwards [eventually_all.mpr ha] with s hh
  exact Fin.cons_injective_iff.mpr ⟨by rintro ⟨j,hj⟩; exact hh j hj.symm, hy⟩

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
