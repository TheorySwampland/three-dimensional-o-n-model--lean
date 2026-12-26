module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Definition

/-! Time reflection conjugates the homogeneous twist. A site mirror
therefore expresses the complex density as a product of half densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

open Large (twist uniform action contact wedge)
open Large.Spectrum (step)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
  (R : Mirror p 0) (β : ℝ) (i j : Fin N) (t : ℝ)

def drift (s r : Spin N) : ℂ :=
  ((β * (Real.cosh t - 1) * contact i j s r : ℝ) : ℂ) +
    Complex.I * ((β * Real.sinh t * wedge i j s r : ℝ) : ℂ)

theorem conj_drift (s r : Spin N) : conj (drift β i j t s r) = drift β i j t r s := by
  simp only [drift, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, contact, wedge]
  push_cast
  ring

theorem twist_eq (σ : T → Spin N) :
    twist Prod.fst (Large.target p) (fun _ => β) i j (fun e => t * uniform e) σ =
      ∑ x, drift β i j t (σ x) (σ (x + step p 0)) := by
  simp [twist, uniform, Fintype.sum_prod_type, Fin.sum_univ_three, drift, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_add_distrib, Large.target, step]

def shared (σ : T → Spin N) : ℂ :=
  ∑ x, (R.share x 0 : ℂ) * drift β i j t (σ x) (σ (x + step p 0))

theorem continuous_shared : Continuous (shared R β i j t) := by
  have hv (x : T) (k : Fin N) : Continuous (fun σ : T → Spin N => (σ x).val k) :=
    LeeYang.continuous_bias x k
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  exact (Complex.continuous_ofReal.comp
    (continuous_const.mul (((hv _ _).mul (hv _ _)).add ((hv _ _).mul (hv _ _))))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (((hv _ _).mul (hv _ _)).sub ((hv _ _).mul (hv _ _))))))

theorem dependsOn_shared : DependsOn (shared R β i j t) R.half := by
  intro σ η h
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hs : R.share x 0 = 0
  · simp [hs]
  · obtain ⟨hx, hx'⟩ := R.inside x 0 hs
    rw [h x hx, h _ hx']

theorem shared_eq (hR : NoCross R) (σ : T → Spin N) :
    twist Prod.fst (Large.target p) (fun _ => β) i j (fun e => t * uniform e) σ =
      shared R β i j t σ + conj (shared R β i j t (σ ∘ R.map)) := by
  let e := R.equiv.trans (Equiv.subRight (step p 0))
  have hc : conj (shared R β i j t (σ ∘ R.map)) =
      ∑ x, (R.share (R.map x - step p 0) 0 : ℂ) * drift β i j t (σ x) (σ (x + step p 0)) := by
    rw [shared, map_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : R.map (R.map x - step p 0) = x + step p 0 := by rw [← R.normal, R.involutive]
    change conj ((R.share (R.map x - step p 0) 0 : ℂ) *
      drift β i j t (σ (R.map (R.map x - step p 0))) (σ (R.map (R.map x - step p 0 + step p 0)))) = _
    rw [h1, sub_add_cancel, R.involutive, map_mul, Complex.conj_ofReal, conj_drift]
  rw [twist_eq, hc, shared, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_mul, ← Complex.ofReal_add, R.normal_share x (hR x), Complex.ofReal_one, one_mul]

def half (σ : T → Spin N) : ℂ :=
  Complex.exp (shared R β i j t σ + (β * R.part σ : ℝ))

theorem continuous_half : Continuous (half R β i j t) :=
  ((continuous_shared R β i j t).add
    (Complex.continuous_ofReal.comp (continuous_const.mul R.continuous_part))).cexp

theorem dependsOn_half : DependsOn (half R β i j t) R.half := by
  intro σ η h
  rw [half, half, dependsOn_shared R β i j t h, R.dependsOn_part h]

theorem weight_eq (hR : NoCross R) (σ : T → Spin N) :
    weight β p i j t σ = half R β i j t σ * conj (half R β i j t (σ ∘ R.map)) := by
  have hj : R.joint σ = 0 := by simp [Mirror.joint, show ∀ x, x + step p 0 ≠ R.map x from hR]
  rw [weight, action, R.energy_eq, hj, add_zero, shared_eq R β i j t hR,
    Complex.ofReal_exp, half, half, ← Complex.exp_conj, map_add, Complex.conj_ofReal,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
