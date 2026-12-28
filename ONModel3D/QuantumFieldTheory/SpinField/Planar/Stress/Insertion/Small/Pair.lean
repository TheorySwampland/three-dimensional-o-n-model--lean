module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Lipschitz
public import NonzeroQFT.AngularVolume

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Integrate first over the stress variable and then over the magnetic
box. The amplitude bound on the two small tests suffices. -/

open Function (update)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Fixed.Construction.ContactGrid (test_lipschitz)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ C L : ℝ} {n j k : ℕ}
  {v : Fin 3 → RealTest} {y : Config 2 n} {x : Point 2}

variable {i b : Fin n} {f : Fin n → SpinTest 2} {g h : SpinTest 2}
  {d R A : ℝ}

def support (f : Fin n → SpinTest 2) (i : Fin n) := tsupport ⇑(f i)

theorem updated_support (i b : Fin n) (hg : WardCell d R x g) (hh : WardCell d R x h)
    (k : Fin n) :
    tsupport ⇑(update (update f i g) b h k) ⊆ slot (support f) i b x d k := by
  by_cases hkb : k = b
  · subst k
    simpa only [Function.update_self, slot, or_true, ite_true] using hh.support
  rw [Function.update_of_ne hkb]
  by_cases hki : k = i
  · subst k
    simpa only [Function.update_self, slot, true_or, ite_true] using hg.support
  simp [slot, hki, hkb, support]

theorem updated_bound (i b : Fin n) (hg : WardCell d R x g) (hh : WardCell d R x h)
    (hf : ∀ k p l, |f k p l| ≤ A) (k : Fin n) (p : Point 2) (l : Fin 2) :
    |update (update f i g) b h k p l| ≤ max A R := by
  by_cases hkb : k = b
  · subst k
    rw [Function.update_self, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (h p) l).trans ((hh.value p).trans (le_max_right _ _))

  rw [Function.update_of_ne hkb]
  by_cases hki : k = i
  · subst k
    rw [Function.update_self, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (g p) l).trans ((hg.value p).trans (le_max_right _ _))
  rw [Function.update_of_ne hki]
  exact (hf k p l).trans (le_max_left _ _)

theorem box_integral (hc : G.IsConformal (fun _ => Δ)) (hv : ∀ a, HasCompactSupport ⇑(v a))
    (hC : 0 < C) (hb : CenterBound G Δ n v C)
    {U : Fin n → Set (Point 2)} (hu : ∀ k, MeasurableSet (U k)) (i b : Fin n)
    (hd : 0 < d) (x : Point 2) (hA : IntegrableOn (major Δ i d) (box U i b x d))
    (hf : ∀ k p l, |f k p l| ≤ A)
    (hs : ∀ k, tsupport ⇑(f k) ⊆ slot U i b x d k)
    (k : ℕ) (hi : Integrable (exteriorDensity G f (strain v) k)) :
    |∫ p, exteriorDensity G f (strain v) k p| ≤
      ((Fintype.card (Fin n → Fin 2):ℝ) * C * A^n) *
        ∫ y in box U i b x d, major Δ i d y := by
  let E := (Fintype.card (Fin n → Fin 2):ℝ) * C * A^n
  have hm := box_measurable hu i b x d
  unfold IntegrableOn at hA
  have he' : IntegrableOn (fun y => E * major Δ i d y) (box U i b x d) := hA.const_mul E
  have hs' := he'.integrable_indicator hm
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi, ← Real.norm_eq_abs]

  refine (norm_integral_le_of_norm_le hs' ?_).trans_eq ?_
  · filter_upwards [ae_injective_config n] with y hy
    exact slice_le hc hv hC hb i hy hd f hf _ hs k
  rw [integral_indicator hm, integral_const_mul]

theorem pair_estimate (hc : G.IsConformal (fun _ => Δ))
    (hΔ : 0 < Δ) (hu : Δ < 3/4) (hv : ∀ a, HasCompactSupport ⇑(v a))
    (hC : 0 < C) (hb : CenterBound G Δ n v C) (hf : ∀ k, HasCompactSupport ⇑(f k))
    (hib : i ≠ b) (R : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, 0 < d → 4*d ≤ 1 → ∀ (x : Point 2) (g h : SpinTest 2),
      WardCell d R x g → WardCell d R x h →
        ∀ k, Integrable (exteriorDensity G (update (update f i g) b h) (strain v) k) →
          |∫ p, exteriorDensity G (update (update f i g) b h) (strain v) k p| ≤
            D * d^(6-2*Δ) * penalty d := by
  have hfin (k : Fin n) : volume (support f k) ≠ ⊤ := (hf k).measure_lt_top.ne
  have hmeas (k : Fin n) : MeasurableSet (support f k) := (isClosed_tsupport _).measurableSet
  obtain ⟨A,hA,ha,_⟩ := test_lipschitz f
  obtain ⟨E,hE,he⟩ := major_integral hΔ hu hfin hib
  have ht : 0 < max A R := hA.trans_le (le_max_left _ _)
  have hp : 0 < (Fintype.card (Fin n → Fin 2):ℝ) := by positivity

  refine ⟨((Fintype.card (Fin n → Fin 2):ℝ) * C * (max A R)^n) * E,
    by positivity, fun d hd hd' x g h hg hh k hi => ?_⟩
  obtain ⟨hI,hb'⟩ := he d hd hd' x
  refine (box_integral hc hv hC hb hmeas i b hd x hI
    (updated_bound i b hg hh ha) (updated_support i b hg hh) k hi).trans ?_
  refine (mul_le_mul_of_nonneg_left hb' (by positivity :
    0 ≤ (Fintype.card (Fin n → Fin 2):ℝ) * C * (max A R)^n)).trans_eq ?_
  ring

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
