module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Cauchy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Expand

/-! Restricting a pair of the marks to a family of thin sets. The other labels carry the
entire box as their window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset

variable {n : ℕ} {f : Fin n → Fin N → ℝ} {k l : Fin n} {ι : Type}

/-- The product on all labels other than `k`, with weight `w` on `l`. -/
def otherProduct (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (f : Fin n → Fin N → ℝ) (k l : Fin n) (w : Site → ℝ) (σ : SpinConfiguration N) : ℂ :=
  ∏ a ∈ univ.erase k, doubleWindow i j ν L R (f a) (if a = l then w else 1) σ

theorem continuous_otherProduct (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin n → Fin N → ℝ) (k l : Fin n) (w : Site → ℝ) :
    Continuous (otherProduct i j ν L R f k l w) :=
  continuous_finsetProd _ fun _ _ => continuous_doubleWindow _ _ _ _ _ _ _

theorem otherProduct_sum (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin n → Fin N → ℝ) (hkl : k ≠ l) (T : Finset ι) (b : ι → ℝ)
    (w : ι → Site → ℝ) (σ : SpinConfiguration N) :
    otherProduct i j ν L R f k l (fun x => ∑ t ∈ T, b t * w t x) σ =
      ∑ t ∈ T, (b t : ℂ) * otherProduct i j ν L R f k l (w t) σ := by
  let Z := ∏ a ∈ (univ.erase k).erase l, doubleWindow i j ν L R (f a) 1 σ
  have he (v) : otherProduct i j ν L R f k l v σ = doubleWindow i j ν L R (f l) v σ * Z := by
    rw [otherProduct, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hkl.symm, mem_univ l⟩), ite_eq_left rfl]
    exact congrArg _ (prod_congr rfl fun a ha => by rw [ite_eq_right (ne_of_mem_erase ha)])
  simp only [he, doubleWindow_sum, sum_mul, mul_assoc]

theorem product_pair_eq (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (L R : ℕ) (f : Fin n → Fin N → ℝ) (hkl : k ≠ l) (u v : Site → ℝ) :
    (∫ σ, doubleWindow i j ν L R (f k) u σ * otherProduct i j ν L R f k l v σ ∂ν.toMeasure).re =
      ∑ x ∈ tables L R (Fin n), u (x k) * v (x l) *
        ((1 / (R : ℝ) ^ 3) ^ n * Circle.word i j ν R f x univ univ) := by
  let w (a) := if a = k then u else if a = l then v else (1 : Site → ℝ)
  have hw (σ) : ∏ a, doubleWindow i j ν L R (f a) (w a) σ =
      doubleWindow i j ν L R (f k) u σ * otherProduct i j ν L R f k l v σ := by
    rw [← mul_prod_erase _ _ (mem_univ k), otherProduct]
    refine congrArg₂ (· * ·) (by simp [w]) (prod_congr rfl fun a ha => ?_)
    simp only [w, ite_eq_right (ne_of_mem_erase ha)]
  have hw' (x : Fin n → Site) : ∏ a, w a (x a) = u (x k) * v (x l) := by
    rw [← mul_prod_erase _ _ (mem_univ k),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hkl.symm, mem_univ l⟩),
      prod_eq_one fun a ha => by
        simp [w, ne_of_mem_erase ha, ne_of_mem_erase (mem_of_mem_erase ha)]]
    simp [w, hkl.symm]
  simpa only [hw, hw'] using window_product_eq i j ν L R f w

theorem otherProduct_square (h : Chain.Moment i j ν) (L n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (f : Fin n → Fin N → ℝ),
      (∀ a, ∑ t ∈ univ.erase i, f a t ^ 2 = 1) →
      ∀ k l : Fin n, k ≠ l → ∀ (T : Finset ι) (w : ι → Site → ℝ),
        (∀ x, ∑ t ∈ T, |w t x| ≤ 3) →
        ∑ t ∈ T, (∫ σ, ‖otherProduct i j ν L R f k l (w t) σ‖ ^ 2 ∂ν.toMeasure) ≤ C := by
  obtain ⟨C, hc, hC⟩ := doubleWindow_product h L n
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC] with R hR f hf k l hkl T w hw
  obtain ⟨b, hb, hs⟩ := square_signs ν.toMeasure T
    (fun t => continuous_otherProduct i j ν L R f k l (w t))
  refine hs.trans ?_
  simp only [← otherProduct_sum i j ν L R f hkl T b w]
  refine hR f _ (univ.erase k) hf fun a x => ?_
  split_ifs
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => ?_).trans (hw x))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb t)
  · norm_num

/-- In a pair of restricted windows it suffices that the sum of the second moments in the
first family is small, and that the second family has bounded overlap. -/
theorem product_pair_small (h : Chain.Moment i j ν) (L n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ R : ℕ in atTop, ∀ (f : Fin n → Fin N → ℝ),
      (∀ a, ∑ t ∈ univ.erase i, f a t ^ 2 = 1) →
      ∀ k l : Fin n, k ≠ l → ∀ (T : Finset ι) (u v : ι → Site → ℝ),
        (∑ t ∈ T, ∫ σ, ‖doubleWindow i j ν L R (f k) (u t) σ‖ ^ 2 ∂ν.toMeasure) ≤ η →
        (∀ x, ∑ t ∈ T, |v t x| ≤ 3) →
        ∑ t ∈ T, ∑ x ∈ tables L R (Fin n), u t (x k) * v t (x l) *
          ((1 / (R : ℝ) ^ 3) ^ n * Circle.word i j ν R f x univ univ) ≤ ε := by
  obtain ⟨C, hc, hC⟩ := otherProduct_square (ι := ι) h L n
  let δ := ε / (2 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ * (ε / 2), by positivity, ?_⟩
  filter_upwards [hC] with R hR f hf k l hkl T u v hu hv
  have h1 := hR f hf k l hkl T v hv
  simp only [← product_pair_eq i j ν L R f hkl]
  refine (sum_le_sum fun t _ => integral_product_cap
    (continuous_doubleWindow i j ν L R (f k) (u t))
    (continuous_otherProduct i j ν L R f k l (v t)) hδ).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left h1 hδ.le)).trans_eq ?_
  rw [inv_mul_cancel_left₀ hδ.ne']
  unfold δ
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
