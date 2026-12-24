module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Layer
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Twist
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Pattern

/-! Folding across planes orthogonal to a coordinate direction,
continuity/fold-spectrum.md, section 1. The bonds in this direction are
untwisted. A table which does not depend on the layer picks up a square wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {B : Type} [Fintype B]

/-- The coordinates of a layer as real features. -/
def feature (z : B × Fin N) : C(B → Spin N, ℝ) :=
  ⟨fun x => (x z.1).val z.2,
    (EuclideanSpace.proj z.2).continuous.comp (continuous_subtypeVal.comp (continuous_apply z.1))⟩

theorem sum_feature (x y : B → Spin N) :
    (∑ z, feature z x * feature z y) = ∑ b, ⟪(x b).val, (y b).val⟫_ℝ := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable (β : ℝ) (i j : Fin N)

/-- The exponent of the bonds inside a layer. The direction `d` leads to the
next layer. -/
def inner (d : Fin 3) (ν : Fin 3 → B → B) (α : B → Fin 3 → ℝ) (x : B → Spin N) : ℂ :=
  ∑ b, ∑ k ∈ Finset.univ.erase d, bond β i j (α b k) (x b) (x (ν k b))

theorem continuous_inner (d : Fin 3) (ν : Fin 3 → B → B) (α : B → Fin 3 → ℝ) :
    Continuous (inner β i j d ν α) :=
  continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun k _ =>
    (continuous_bond β i j (α b k)).comp (f := fun x : B → Spin N => (x b, x (ν k b)))
      ((continuous_apply b).prodMk (continuous_apply (ν k b)))

theorem star_inner (d : Fin 3) (ν : Fin 3 → B → B) (α : B → Fin 3 → ℝ) (x : B → Spin N) :
    star (inner β i j d ν α x) = inner β i j d ν (fun b k => -α b k) x := by
  simp only [inner, star_sum, star_bond]

variable {T : Type} [AddCommGroup T] [Fintype T] {β}

/-- One folding in a coordinate direction. The chart lists the sites by layers
which are joined by the bonds in direction `d`. -/
theorem norm_twisted_le (hβ : 0 ≤ β) (p : Site →+ T) (d : Fin 3) {m L : ℕ} (hm : 0 < m)
    [NeZero (2 * m * L)] (e : Fin (2 * m * L) × B ≃ T) (ν : Fin 3 → B → B)
    (hd : ∀ k b, e (k, b) + p (Pi.single d 1) = e (k + 1, b))
    (hν : ∀ k b n, n ≠ d → e (k, b) + p (Pi.single n 1) = e (k, ν n b))
    {a a' : T × Fin 3 → ℝ} (α : B → Fin 3 → ℝ)
    (ha : ∀ k b n, a (e (k, b), n) = if n = d then 0 else α b n)
    (ha' : ∀ k b n, a' (e (k, b), n) = if n = d then 0 else square L (k : ℕ) * α b n) :
    ‖twisted β p i j a‖ ≤ (twisted β p i j a').re := by
  have hs (s : ℕ → ℝ) (c : T × Fin 3 → ℝ)
      (hc : ∀ k b n, c (e (k, b), n) = if n = d then 0 else s k * α b n) :
      twisted β p i j c = loop (prior B N) (2 * m * L) (fun k => layer β feature
        (fun x => Complex.exp (inner β i j d ν (fun b n => s k * α b n) x))) := by
    rw [twisted_eq_loop e β p i j c (fun k x y => inner β i j d ν (fun b n => s k * α b n) x +
      ((β * ∑ z, feature z x * feature z y : ℝ) : ℂ))]
    · refine congrArg (loop (prior B N) (2 * m * L)) (funext fun k => funext fun x =>
        funext fun y => ?_)
      rw [Complex.exp_add, ← Complex.ofReal_exp]
      rfl
    · intro τ
      rw [exponent, ← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_feature, Finset.mul_sum, Complex.ofReal_sum, inner, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d)]
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [hc, ite_eq_right (Finset.ne_of_mem_erase hn), hν k b n (Finset.ne_of_mem_erase hn)]
        simp only [unroll, Equiv.symm_apply_apply]
      · rw [hc, ite_eq_left rfl, hd, bond_zero]
        simp only [unroll, Equiv.symm_apply_apply]
  have hw : Continuous fun x : B → Spin N => Complex.exp (inner β i j d ν α x) :=
    Complex.continuous_exp.comp (continuous_inner β i j d ν α)
  have h := norm_layer_le (prior B N) hβ feature hw (L := L) hm
  rw [hs (fun _ => 1) a (by simpa only [one_mul] using ha), hs (fun k => square L k) a' ha']
  simp only [one_mul]
  refine h.trans_eq (congrArg (fun A : ℕ → (B → Spin N) → (B → Spin N) → ℂ =>
    (loop (prior B N) (2 * m * L) A).re) (funext fun k => ?_))
  congr 1
  funext x
  have he : Even ((k : ℤ) / (L : ℤ)) ↔ Even (k / L) := by
    rw [← Int.natCast_div, Int.even_natCast]
  by_cases hk : Even (k / L)
  · rw [turned, ite_eq_left hk]
    simp only [square, he, hk, ite_true, one_mul]
  · rw [turned, ite_eq_right hk]
    simp only [square, he, hk, ite_false, neg_mul, one_mul, ← star_inner]
    exact (Complex.exp_conj _).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
