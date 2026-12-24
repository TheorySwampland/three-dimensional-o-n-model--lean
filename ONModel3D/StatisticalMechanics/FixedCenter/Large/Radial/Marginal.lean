module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Length
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Lower
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrating the new spins and their lengths leaves the old spins with one
factor for every new site, uniform-phase-diagram/arm/radial.md, lines 16–24. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection
open scoped InnerProductSpace

variable {I E P : Type} [Fintype I] [Fintype E] [Fintype P] {N : ℕ+} {R : ℝ}

/-- A polynomial of the old spins. -/
def old : Poly I N →ₐ[ℝ] Poly (I ⊕ P) N := rename (Prod.map Sum.inl id)

omit [Fintype I] [Fintype P] in
theorem ev_old (T : Poly I N) (σ : I ⊕ P → Spin N) :
    ev (old T) σ = ev T fun i => σ (Sum.inl i) := by
  rw [ev, old, eval_rename]
  rfl

namespace Frame

variable (M : Frame I E P)

/-- The action of the old spins. -/
def base (a : Fin N) : Poly I N := act a M.source M.target M.coupling M.field 0

/-- The force on a new spin as a vector. -/
def pole (a : Fin N) (p : P) (s : I → Spin N) : SpinSpace N :=
  WithLp.toLp 2 fun k => M.strength p * ((s (M.left p)).val k + (s (M.right p)).val k) +
    if k = a then M.pull else 0

omit [Fintype I] [Fintype E] [Fintype P] in
theorem continuous_pole (a : Fin N) (p : P) : Continuous (M.pole a p) := by
  have hv (i : I) (l : Fin N) : Continuous fun σ : I → Spin N => (σ i).val l :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply i))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
    (continuous_const.mul ((hv _ k).add (hv _ k))).add continuous_const)

theorem ev_action_old (a : Fin N) (t : P → ℝ) (σ : I ⊕ P → Spin N) :
    ev (M.action a t) σ = ev (M.base a) (fun i => σ (Sum.inl i)) +
      ∑ p, t p * ⟪(σ (Sum.inr p)).val, M.pole a p fun i => σ (Sum.inl i)⟫_ℝ := by
  rw [ev_action]
  congr 1
  · simp only [action, base, act, tail, head, bond, tilt, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero,
      add_zero, ev_add, ev_sum, ev_mul, ev_C, ev_X]
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [PiLp.inner_apply, lean_eq]
    simp only [ev_add, ev_mul, ev_C, ev_sum, ev_X, pole, RCLike.inner_apply, conj_trivial, add_mul,
      ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_add, Finset.mul_sum]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

theorem moment_old (a : Fin N) (T : Poly I N) (t : P → ℝ) : M.moment a (old T) t =
    ∫ s, ev T s * Real.exp (ev (M.base a) s) * ∏ p, psi (t p) (M.pole a p s) ∂prior I N := by
  let e := MeasurableEquiv.sumPiEquivProdPi fun _ : I ⊕ P => Spin N
  have hm : MeasurePreserving e.symm ((prior I N).prod (prior P N)) (prior (I ⊕ P) N) :=
    measurePreserving_sumPiEquivProdPi_symm fun _ : I ⊕ P => sphereLaw N
  let G (x : (I → Spin N) × (P → Spin N)) : ℝ := ev T x.1 * Real.exp (ev (M.base a) x.1) *
    ∏ p, Real.exp (t p * ⟪(x.2 p).val, M.pole a p x.1⟫_ℝ)
  have hG : Continuous G := (((continuous_ev T).comp continuous_fst).mul
    ((continuous_ev _).comp continuous_fst).rexp).mul (continuous_finsetProd _ fun p _ =>
      (continuous_const.mul ((continuous_subtypeVal.comp ((continuous_apply p).comp
        continuous_snd)).inner (𝕜 := ℝ) ((M.continuous_pole a p).comp continuous_fst))).rexp)
  have h1 : M.moment a (old T) t = ∫ x, G x ∂(prior I N).prod (prior P N) := by
    rw [moment_apply, total, ← hm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [ev_old, ev_action_old, Real.exp_add, Real.exp_sum, ← mul_assoc]
    rfl
  rw [h1, integral_prod _ (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only [G]
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod fun p (ω : Spin N) =>
    Real.exp (t p * ⟪ω.val, M.pole a p s⟫_ℝ)

/-- The integral over all lengths with one factor at every new site. -/
theorem gauss_old (hR : 0 ≤ R) (a : Fin N) (T : Poly I N) (g : P → C(ℝ, ℝ))
    (F : C(P → ℝ, ℝ)) (hF : ∀ t, F t = ∏ p, g p (t p)) :
    gauss (N - 1) R (F * M.moment a (old T)) =
      ∫ s, ev T s * Real.exp (ev (M.base a) s) * ∏ p, reach (g p) R (M.pole a p s) ∂prior I N := by
  let f (p : P) (s : I → Spin N) (r : ℝ) : ℝ :=
    g p r * Real.exp (-(r ^ 2 / 2)) * psi r (M.pole a p s)
  have hf (p : P) : Continuous fun x : (I → Spin N) × ℝ => f p x.1 x.2 :=
    (((g p).continuous.comp continuous_snd).mul
      (((continuous_snd.pow 2).div_const 2).neg.rexp)).mul
        (continuous_psi.comp (continuous_snd.prodMk ((M.continuous_pole a p).comp continuous_fst)))
  have h1 (t : P → Set.Icc (0 : ℝ) R) : (F * M.moment a (old T)) (len t) * density (len t) =
      ∫ s, ev T s * Real.exp (ev (M.base a) s) * ∏ p, f p s (t p) ∂prior I N := by
    rw [ContinuousMap.mul_apply, moment_old, hF, mul_right_comm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, density, ← Finset.sum_neg_distrib,
      Real.exp_sum]
    simp only [len]
    ring
  rw [gauss_apply]
  simp only [h1]
  have hc : Continuous fun x : (P → Set.Icc (0 : ℝ) R) × (I → Spin N) =>
      ev T x.2 * Real.exp (ev (M.base a) x.2) * ∏ p, f p x.2 (x.1 p) :=
    (((continuous_ev T).comp continuous_snd).mul ((continuous_ev _).comp continuous_snd).rexp).mul
      (continuous_finsetProd _ fun p _ => (hf p).comp (continuous_snd.prodMk
        (continuous_subtypeVal.comp ((continuous_apply p).comp continuous_fst))))
  rw [integral_integral_swap (f := fun (t : P → Set.Icc (0 : ℝ) R) (s : I → Spin N) =>
    ev T s * Real.exp (ev (M.base a) s) * ∏ p, f p s (t p))
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  refine (integral_fintype_prod_eq_prod fun p (r : Set.Icc (0 : ℝ) R) => f p s r).trans ?_
  exact Finset.prod_congr rfl fun p _ => integral_lengthLaw hR (f p s)

end Frame


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
