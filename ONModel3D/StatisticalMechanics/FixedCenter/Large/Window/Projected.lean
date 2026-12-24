module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Bound

/-! The variance bound for visible polynomials on a finite quotient, from
center-kernel/projection.md, (1), and center/transport.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open LeeYang PhaseDiagram LayerBridge.Capacity
open Projection (Poly ev act visible)
open Response (tilt)

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem tilt_eq_act {T : Type} [Fintype T] [AddCommGroup T] (β : ℝ) (p : Site →+ T) (e : Fin N)
    (h : ℝ) (B : Poly T N) : (fun σ => tilt β p e h σ + ev B σ) =
      ev (act e Prod.fst (target p) (fun _ => β) (fun _ => h) B) := by
  funext σ
  rw [Projection.ev_act, Plane.energy, Response.exchange_eq, tilt, Response.total_eq]
  have hp : projection (fun _ => h) e σ = h * projection (fun _ : T => (1:ℝ)) e σ := by
    simp only [projection, one_mul, Finset.mul_sum]
  rw [hp]

theorem polynomialVariance {T : Type} [Fintype T] [AddCommGroup T] (hβ : 0 ≤ β) (p : Site →+ T)
    {e a : Fin N} (hae : a ≠ e) : PolynomialVariance β p e a := by
  classical
  intro h hh B F hB hF hd
  let O := Projection.outside e a
  have hc : Projection.Curved e a B (h / 4) := by
    intro σ v
    let d (x : T × Fin N) : ℝ := if x.2 ∈ O then v x.1 x.2 else 0
    have hs (t : T) (f : Fin N → ℝ) : ∑ k, d (t, k) * f k = ∑ k ∈ O, v t k * f k := by
      simp only [d, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have h1 := hd σ d
    have h2 : ∑ x, ∑ y, d x * d y *
        ev (MvPolynomial.pderiv y (MvPolynomial.pderiv x B)) σ =
        ∑ t, ∑ t', ∑ k ∈ O, ∑ l ∈ O, v t k * v t' l *
          ev (MvPolynomial.pderiv (t, k) (MvPolynomial.pderiv (t', l) B)) σ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h3 (k : Fin N) : ∑ y, d (t, k) * d y *
          ev (MvPolynomial.pderiv y (MvPolynomial.pderiv (t, k) B)) σ =
          d (t, k) * ∑ t', ∑ l ∈ O, v t' l *
            ev (MvPolynomial.pderiv (t, k) (MvPolynomial.pderiv (t', l) B)) σ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [← hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [MvPolynomial.pderiv_comm (t', l) (t, k), mul_assoc]
      simp only [h3]
      rw [hs]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ x, d x ^ 2 = ∑ t, ∑ k ∈ O, v t k ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      have := hs t fun k => d (t, k)
      simp only [← sq] at this
      rw [this]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [d, hk, ite_true, sq]
    rwa [h2, h4] at h1
  have hv := Projection.variance_le (u := Prod.fst) (v := target p) (J := fun _ => β) (h := h)
    hae.symm hB hF (fun _ => hβ) (by positivity) (by linarith) hc
  rw [tilt_eq_act]
  refine hv.trans ?_
  have hk : 1 / (h - 2 * (h / 4)) = 2 / h := by field_simp; norm_num
  rw [hk]
  refine mul_le_mul_of_nonneg_left (mean_mono (Projection.continuous_ev _)
    (continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun k _ =>
      (Projection.continuous_ev _).pow 2)
    (continuous_finsetSum _ fun x _ => (Projection.continuous_ev _).pow 2) fun σ => ?_)
      (by positivity)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- The input of the angle integration. The only remaining hypothesis is the
variance bound for the projected squares. -/
theorem windowBound_of_projected (hN : 12 ≤ N.val) (hβ : 0 < β)
    (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j)
    (hP : ∀ e b c : Fin N, e ≠ b → c ≠ b → c ≠ e → Response.Projected β e b c) :
    Angle.WindowBound N β i j :=
  windowBound_of_variance hN hβ hz hij hP fun c n _ _ hae =>
    polynomialVariance hβ.le (c.map n) hae

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
