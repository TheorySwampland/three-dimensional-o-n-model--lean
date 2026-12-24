module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Space
import ONModel3D.StatisticalMechanics.BondTransform

/-! A reading orthogonal to all rotations of polynomials is constant,
center-kernel/projection.md, lines 194–200. The mixed rotations generate the
visible ones by commutators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} {y : Space I N}

/-- The reading `y` is orthogonal to the rotations of one plane at every site. -/
def Fixed (y : Space I N) (k l : Fin N) : Prop :=
  ∀ (i : I) (q : Poly I N), ⟪y, read (rot k l (Pi.single i 1) q)⟫_ℝ = 0

theorem rot_swap {k l : Fin N} (h : k ≠ l) (i : I) (q : Poly I N) :
    rot l k (Pi.single i 1) q = -rot k l (Pi.single i 1) q := by
  rw [rot_single h, rot_single h.symm, neg_sub]

theorem Fixed.swap {k l : Fin N} (h : k ≠ l) (hy : Fixed y k l) : Fixed y l k := fun i q => by
  rw [rot_swap h, map_neg, inner_neg_right, hy, neg_zero]

theorem rot_bracket {k l m : Fin N} (hk : m ≠ k) (hl : m ≠ l) (h : k ≠ l) (i : I) (q : Poly I N) :
    rot k l (Pi.single i 1) q =
      rot m l (Pi.single i 1) (rot m k (Pi.single i 1) q) -
        rot m k (Pi.single i 1) (rot m l (Pi.single i 1) q) := by
  have hx (c d : Fin N) (hcd : c ≠ d) (e : Fin N) (i' : I) :
      pderiv (i, c) (X (i', e) : Poly I N) = if i' = i ∧ e = c then 1 else 0 := by
    rw [pderiv_X, Pi.single_apply]
    simp only [Prod.mk.injEq]
  simp only [rot_single hk, rot_single hl, rot_single h, map_sub, Derivation.leibniz, smul_eq_mul,
    pderiv_X, Pi.single_apply, Prod.mk.injEq, true_and, hk, hl, h, hk.symm, hl.symm, h.symm,
    ite_true, ite_false, mul_zero, mul_one, add_zero,
    pderiv_comm (i, m) (i, k), pderiv_comm (i, m) (i, l), pderiv_comm (i, k) (i, l)]
  ring

theorem Fixed.bracket {k l m : Fin N} (hk : m ≠ k) (hl : m ≠ l) (h : k ≠ l)
    (h1 : Fixed y m k) (h2 : Fixed y m l) : Fixed y k l := fun i q => by
  rw [rot_bracket hk hl h, map_sub, inner_sub_right, h1, h2, sub_zero]

/-- The rotations of one axis are sufficient. -/
theorem fixed_all (h : ∀ k, k ≠ a → Fixed y a k) (k l : Fin N) (hkl : k ≠ l) : Fixed y k l := by
  by_cases hk : k = a
  · exact hk ▸ h l (hk ▸ hkl.symm)
  by_cases hl : l = a
  · exact hl ▸ (h k hk).swap (Ne.symm hk)
  · exact Fixed.bracket (Ne.symm hk) (Ne.symm hl) hkl (h k hk) (h l hl)

omit [DecidableEq I] in
theorem inner_rot {k l : Fin N} (h : k ≠ l) (r : I → ℝ) (p q : Poly I N) :
    ⟪read p, read (rot k l r q)⟫_ℝ = -⟪read (rot k l r p), read q⟫_ℝ := by
  have hi := integral_rot h r (p * q)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, integral_ev_add] at hi
  rw [inner_read, inner_read]
  simp only [ev_mul] at hi
  simp only [mul_comm (ev (rot k l r p) _)]
  linarith only [hi]

omit [DecidableEq I] in
theorem ev_eq_zero {p : Poly I N} (h : read p = 0) (σ : I → Spin N) : ev p σ = 0 := by
  have hn := norm_read_sq p
  rw [h, norm_zero, zero_pow two_ne_zero] at hn
  have ha := (integral_eq_zero_iff_of_nonneg (fun σ => sq_nonneg (ev p σ)) (integrable_sq p)).mp
    hn.symm
  have : (prior I N).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : I => sphereLaw N)
  have hc := (Continuous.ae_eq_iff_eq (prior I N) ((continuous_ev p).pow 2) continuous_const).mp ha
  exact sq_eq_zero_iff.mp (congrFun hc σ)

theorem inner_of_fixed (hab : a ≠ b) (h : ∀ k l, k ≠ l → Fixed y k l) (p : Poly I N) :
    ⟪y, read p⟫_ℝ = ⟪y, read (1 : Poly I N)⟫_ℝ * ∫ σ, ev p σ ∂prior I N := by
  let W := (restrictTotalDegree (I × Fin N) ℝ p.totalDegree).map (read (I := I) (N := N))
  have : FiniteDimensional ℝ W := inferInstanceAs (FiniteDimensional ℝ
    ↥((restrictTotalDegree (I × Fin N) ℝ p.totalDegree).map (read (I := I) (N := N))))
  obtain ⟨q, hq, he⟩ := Submodule.starProjection_apply_mem W y
  have hd : q.totalDegree ≤ p.totalDegree := (mem_restrictTotalDegree _ _ _).mp hq
  have hi (g : Poly I N) (hg : g.totalDegree ≤ p.totalDegree) :
      ⟪read q, read g⟫_ℝ = ⟪y, read g⟫_ℝ := by
    have hw : read g ∈ W := ⟨g, (mem_restrictTotalDegree _ _ _).mpr hg, rfl⟩
    have h0 := Submodule.starProjection_inner_eq_zero (K := W) y (read g) hw
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [he, h0]
  have hz (i : I) (k l : Fin N) (hkl : k ≠ l) (σ : I → Spin N) :
      ev (rot k l (Pi.single i 1) q) σ = 0 := by
    refine ev_eq_zero ?_ σ
    have h1 := inner_rot hkl (Pi.single i 1) q (rot k l (Pi.single i 1) q)
    have h2 := (totalDegree_rot_le hkl (Pi.single i 1) _).trans
      ((totalDegree_rot_le hkl (Pi.single i 1) q).trans hd)
    rw [hi _ h2, h k l hkl, zero_eq_neg] at h1
    exact inner_self_eq_zero.mp h1
  let σ₀ : I → Spin N := fun _ => ⟨PhaseDiagram.Length.pole a,
    mem_sphere_zero_iff_norm.mpr (by simp [PhaseDiagram.Length.pole])⟩
  have hc : ev q = fun _ => ev q σ₀ := funext fun σ => ev_constant hab hz σ σ₀
  have h1 := hi p le_rfl
  have h2 := hi 1 (by simp)
  rw [inner_read, hc] at h1 h2
  simp only [ev_one, mul_one, integral_const, probReal_univ, one_smul, integral_const_mul] at h1 h2
  rw [← h1, ← h2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
