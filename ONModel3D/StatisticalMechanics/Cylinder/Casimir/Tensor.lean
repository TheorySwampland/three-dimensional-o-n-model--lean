module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Generator

/-! The infinitesimal rotation of a tensor is the sum of the
infinitesimal actions on its individual slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

variable {J : Type} [Fintype J] [DecidableEq J]

theorem slot (v : Tensor N J) (p : J → Fin N) (a : J) (f : Fin N → ℂ) :
    (∑ q : J → Fin N, ((∏ b ∈ univ.erase a, ((1 : Mat N) (p b) (q b) : ℂ)) •
      f (q a)) * v q) = ∑ k, f k * v (Function.update p a k) := by
  let s := univ.image (Function.update p a)
  have hs (q : J → Fin N) (hq : q ∉ s) : ∃ b : J, b ≠ a ∧ p b ≠ q b := by
    by_contra! h
    apply hq
    refine mem_image.mpr ⟨q a, mem_univ _, ?_⟩
    funext b
    by_cases hb : b = a
    · rw [hb, Function.update_self]
    rw [Function.update_of_ne hb, h b hb]
  rw [← sum_subset (subset_univ s)]
  · unfold s
    rw [sum_image (Function.update_injective p a).injOn]
    refine sum_congr rfl fun k _ => ?_
    have he (b : J) (hb : b ∈ univ.erase a) :
        ((1 : Mat N) (p b) (Function.update p a k b) : ℂ) = 1 := by
      rw [Function.update_of_ne (mem_erase.mp hb).1]
      simp
    rw [prod_eq_one he, one_smul, Function.update_self]
  · intro q _ hq
    obtain ⟨b, hb, he⟩ := hs q hq
    rw [prod_eq_zero (mem_erase.mpr ⟨hb, mem_univ b⟩) (by
      rw [Matrix.one_apply, ite_eq_right he, Complex.ofReal_zero]), zero_smul, zero_mul]

theorem entry_deriv (h : i ≠ j) (p q : J → Fin N) :
    HasDerivAt (fun t => ∏ a, (plane i j t (p a) (q a) : ℂ))
      (∑ a, (∏ b ∈ univ.erase a, ((1 : Mat N) (p b) (q b) : ℂ)) •
        (gen i j (p a) (q a) : ℂ)) 0 := by
  have hd (a : J) : HasDerivAt (fun t => (plane i j t (p a) (q a) : ℂ))
      (gen i j (p a) (q a) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (plane_entry_deriv h (p a) (q a))
  simpa only [plane_zero] using HasDerivAt.fun_finsetProd (u := univ) (fun a _ => hd a)

theorem rotate_deriv (h : i ≠ j) (v : Tensor N J) (p : J → Fin N) :
    HasDerivAt (fun t => rotate (rot h t) v p)
      (∑ a, ∑ k, (gen i j (p a) k : ℂ) * v (Function.update p a k)) 0 := by
  have hd := HasDerivAt.fun_sum (u := univ) (fun q _ => (entry_deriv h p q).mul_const (v q))
  simp only [sum_mul] at hd
  rw [sum_comm] at hd
  have hs (a : J) := slot v p a (fun k => (gen i j (p a) k : ℂ))
  simp_rw [hs] at hd
  exact hd

theorem Regular.intertwine (hr : Regular R) (h : i ≠ j)
    (F : Carrier d →ₗ[ℂ] Tensor N J) (hF : ∀ g v, F (R g v) = rotate g (F v))
    (v : Carrier d) (p : J → Fin N) :
    F (hr.generator i j v) p =
      ∑ a, ∑ k, (gen i j (p a) k : ℂ) * F v (Function.update p a k) := by
  have hd : HasDerivAt (fun t => F (R (rot h t) v) p) (F (hr.generator i j v) p) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J → Fin N => ℂ) p).hasFDerivAt.comp_hasDerivAt
      0 ((F.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hr.orbit h v))
  simp_rw [hF] at hd
  exact hd.unique (rotate_deriv h (F v) p)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
