module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Band

/-! The action of a finite graph as a polynomial and the reduced divergence
of a visible vector field, center-kernel/projection.md, lines 78–100. The
edge term contains the difference of the field at the two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open MvPolynomial LeeYang
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b : Fin N}

/-- The coupling along the edges, the field along `a` and a polynomial potential. -/
def act (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (B : Poly I N) : Poly I N :=
  ∑ e, C (J e) * ∑ k, X (u e, k) * X (v e, k) + ∑ i, C (h i) * X (i, a) + B

omit [DecidableEq I] in
theorem ev_act (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (B : Poly I N)
    (σ : I → Spin N) : ev (act a u v J h B) σ = Plane.energy a u v J h (ev B) σ := by
  simp only [act, ev_add, ev_sum, ev_mul, ev_C, ev_X, Plane.energy, projection,
    LayerBridge.Capacity.exchange]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PiLp.inner_apply]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)

omit [Fintype I] in
theorem pderiv_X_ite (i i' : I) (k l : Fin N) :
    pderiv (i, k) (X (i', l) : Poly I N) = if i' = i ∧ l = k then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  simp only [Prod.mk.injEq]

theorem pderiv_act (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (B : Poly I N) (i : I)
    (k : Fin N) : pderiv (i, k) (act a u v J h B) =
      ∑ e, C (J e) * ((if u e = i then X (v e, k) else 0) + if v e = i then X (u e, k) else 0) +
        (if a = k then C (h i) else 0) + pderiv (i, k) B := by
  have h1 (e : E) : pderiv (i, k) (C (J e) * ∑ l, X (u e, l) * X (v e, l) : Poly I N) =
      C (J e) * ((if u e = i then X (v e, k) else 0) + if v e = i then X (u e, k) else 0) := by
    rw [pderiv_C_mul, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_ite, Finset.sum_add_distrib]
    rw [add_comm]
    congr 2
    · by_cases hu : u e = i <;> simp [hu]
    · by_cases hv : v e = i <;> simp [hv]
  have h2 (i' : I) : pderiv (i, k) (C (h i') * X (i', a) : Poly I N) =
      if i' = i then (if a = k then C (h i) else 0) else 0 := by
    rw [pderiv_C_mul, pderiv_X_ite]
    by_cases hi : i' = i
    · subst hi
      by_cases hk : a = k <;> simp [hk]
    · simp [hi]
  rw [act, map_add, map_add, map_sum, map_sum]
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The field term of a visible vector field. -/
def charge (a b : Fin N) (h : I → ℝ) (w : I → Fin N → Poly I N) : Poly I N :=
  ∑ i, C (h i) * ∑ k ∈ outside a b, X (i, k) * w i k

/-- The reduced divergence of a visible vector field at one site. -/
def reduced (a b : Fin N) (u v : E → I) (J : E → ℝ) (B : Poly I N) (w : I → Fin N → Poly I N)
    (i : I) : Poly I N :=
  ∑ k ∈ outside a b, (pderiv (i, k) (w i k) + w i k * pderiv (i, k) B) +
    ∑ e, C (J e) * ((if u e = i then ∑ k ∈ outside a b, (w (u e) k - w (v e) k) * X (v e, k) else 0) +
      if v e = i then ∑ k ∈ outside a b, (w (v e) k - w (u e) k) * X (u e, k) else 0)

theorem edge_sum (s : Finset (Fin N)) (x y : I) (w : I → Fin N → Poly I N) (Y : I → Poly I N) :
    ∑ i, ∑ k ∈ s, (Y i * (w i k * ((if x = i then X (y, k) else 0) +
        if y = i then X (x, k) else 0)) -
      w i k * X (i, k) * ((if x = i then Y y else 0) + if y = i then Y x else 0)) =
      ∑ i, Y i * ((if x = i then ∑ k ∈ s, (w x k - w y k) * X (y, k) else 0) +
        if y = i then ∑ k ∈ s, (w y k - w x k) * X (x, k) else 0) := by
  rw [Finset.sum_comm]
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The algebra behind both integrations by parts. The array `Y` replaces the
hidden coordinate. -/
theorem sum_reduced (u v : E → I) (J : E → ℝ) (h : I → ℝ) (B : Poly I N)
    (w : I → Fin N → Poly I N) (Y : I → Poly I N) (z : Poly I N) :
    ∑ i, ∑ k ∈ outside a b, (Y i * (pderiv (i, k) (w i k) + w i k * pderiv (i, k)
        (act a u v J h B)) - w i k * X (i, k) * (C (h i) * z +
          ∑ e, C (J e) * ((if u e = i then Y (v e) else 0) + if v e = i then Y (u e) else 0))) =
      ∑ i, Y i * reduced a b u v J B w i - z * charge a b h w := by
  let L (i : I) (k : Fin N) : Poly I N := Y i * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) B)
  let M (e : E) (i : I) (k : Fin N) : Poly I N :=
    Y i * (w i k * ((if u e = i then X (v e, k) else 0) + if v e = i then X (u e, k) else 0)) -
      w i k * X (i, k) * ((if u e = i then Y (v e) else 0) + if v e = i then Y (u e) else 0)
  have hl (i : I) (k : Fin N) (hk : k ∈ outside a b) :
      Y i * (pderiv (i, k) (w i k) + w i k * pderiv (i, k) (act a u v J h B)) -
        w i k * X (i, k) * (C (h i) * z +
          ∑ e, C (J e) * ((if u e = i then Y (v e) else 0) + if v e = i then Y (u e) else 0)) =
        L i k + ∑ e, C (J e) * M e i k - z * (C (h i) * (X (i, k) * w i k)) := by
    rw [pderiv_act, ite_eq_right (mem_outside.mp hk).1.symm, add_zero]
    simp only [L, M, mul_add, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have he : ∑ e, (Y i * (w i k * (C (J e) * if u e = i then X (v e, k) else 0)) +
        Y i * (w i k * (C (J e) * if v e = i then X (u e, k) else 0))) -
        ∑ e, (w i k * X (i, k) * (C (J e) * if u e = i then Y (v e) else 0) +
          w i k * X (i, k) * (C (J e) * if v e = i then Y (u e) else 0)) =
        ∑ e, (C (J e) * (Y i * (w i k * if u e = i then X (v e, k) else 0)) +
          C (J e) * (Y i * (w i k * if v e = i then X (u e, k) else 0)) -
          (C (J e) * (w i k * X (i, k) * if u e = i then Y (v e) else 0) +
            C (J e) * (w i k * X (i, k) * if v e = i then Y (u e) else 0))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    linear_combination he
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => hl i k hk]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ k ∈ outside a b, z * (C (h i) * (X (i, k) * w i k)) =
      z * charge a b h w := by
    simp only [charge, Finset.mul_sum]
  have h2 : ∑ i, ∑ k ∈ outside a b, ∑ e, C (J e) * M e i k =
      ∑ i, Y i * ∑ e, C (J e) * ((if u e = i then ∑ k ∈ outside a b,
        (w (u e) k - w (v e) k) * X (v e, k) else 0) +
          if v e = i then ∑ k ∈ outside a b, (w (v e) k - w (u e) k) * X (u e, k) else 0) := by
    have hc : ∑ i, ∑ k ∈ outside a b, ∑ e, C (J e) * M e i k =
        ∑ e, C (J e) * ∑ i, ∑ k ∈ outside a b, M e i k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    rw [hc]
    simp only [M, edge_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reduced, mul_add]
  exact congrArg (· + _) (Finset.mul_sum _ _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
