module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Complex

/-! Windows of the planar coordinate and the expansion of their products into
tables of labels. A real function on a finite box is the window; a mirror acts
on the window when the box contains the reflected support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open MeasureTheory
open Growth (labels table triple continuous_site)
open Growth.Chain (continuous_labels table_eq)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {f g h k : Site → ℝ}

/-- The window `f` of the planar coordinate over the box `B`. -/
def field (i j : Fin N) (B : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) : ℂ :=
  ∑ x ∈ B, (f x : ℂ) * coord i j (σ x)

theorem continuous_field (i j : Fin N) (B : Finset Site) (f : Site → ℝ) :
    Continuous (field i j B f) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_site i j x)

theorem field_congr {A : Set Site} (hA : ∀ x, f x ≠ 0 → x ∈ A) {σ τ : SpinConfiguration N}
    (h : Set.EqOn σ τ A) : field i j B f σ = field i j B f τ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  · rw [h (hA x hx)]

/-- A mirror acts on the window. -/
theorem field_mirror {θ : Site → Site} (hθ : Function.Involutive θ)
    (hf : ∀ x, f x ≠ 0 → x ∈ B ∧ θ x ∈ B) (σ : SpinConfiguration N) :
    field i j B f (σ ∘ θ) = field i j B (f ∘ θ) σ := by
  classical
  refine Finset.sum_bij_ne_zero (fun x _ _ => θ x) ?_ (fun _ _ _ _ _ _ he => hθ.injective he) ?_ ?_
  · intro x _ hx
    exact (hf x fun h0 => hx (by simp [h0])).2
  · intro y hy h0
    have h1 : f (θ y) ≠ 0 := fun h1 => h0 (by simp [h1])
    exact ⟨θ y, (hf _ h1).1, by simpa [hθ y] using h0, hθ y⟩
  · intro x _ _
    simp [hθ x]

theorem integrable_of_continuous {F : SpinConfiguration N → ℂ} (hF : Continuous F) :
    Integrable F ν.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The mean of a finite real combination of products of labels. -/
theorem integral_expand {ι : Type*} (S : Finset ι) (c : ι → ℝ) (P M : ι → Multiset Site)
    {F : SpinConfiguration N → ℂ}
    (hF : ∀ σ, F σ = ∑ p ∈ S, (c p : ℂ) * labels i j (P p) (M p) σ) :
    (∫ σ, (F σ).re ∂ν.toMeasure) = ∑ p ∈ S, c p * table i j ν (P p) (M p) := by
  simp only [table_eq,← integral_const_mul]
  rw [← integral_finsetSum _ fun p _ =>
    (show Integrable (fun σ => (labels i j (P p) (M p) σ).re) ν.toMeasure from
      (integrable_of_continuous (continuous_labels i j (P p) (M p))).re).const_mul (c p)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [hF,Complex.re_sum,Complex.re_ofReal_mul]

/-- Two ordinary windows against each other. -/
theorem integral_pair : (∫ σ, (field i j B f σ * conj (field i j B g σ)).re ∂ν.toMeasure) =
    ∑ p ∈ B ×ˢ B, f p.1 * g p.2 * table i j ν {p.1} {p.2} := by
  refine integral_expand _ (fun p : Site × Site => f p.1 * g p.2) _ _ fun σ => ?_
  simp only [field,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul_sum,Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [labels,Multiset.map_singleton,Multiset.prod_singleton]
  push_cast
  ring

theorem field_mul (a b : Site → ℝ) (σ : SpinConfiguration N) :
    field i j B a σ * field i j B b σ =
      ∑ p ∈ B ×ˢ B, ((a p.1 * b p.2 : ℝ) : ℂ) * (coord i j (σ p.1) * coord i j (σ p.2)) := by
  simp only [field,Finset.sum_mul_sum,Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-- One double label against two ordinary windows. -/
theorem integral_triple :
    (∫ σ, (coord i j (σ 0) ^ 2 * conj (field i j B f σ * field i j B g σ)).re ∂ν.toMeasure) =
      ∑ p ∈ B ×ˢ B, f p.1 * g p.2 * triple i j ν 0 p.1 p.2 := by
  refine integral_expand _ (fun p : Site × Site => f p.1 * g p.2) (fun _ => {0,0}) (fun p : Site × Site => {p.1,p.2})
    fun σ => ?_
  rw [field_mul,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [labels,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_singleton,Multiset.prod_singleton,map_mul,Complex.conj_ofReal]
  push_cast
  ring

/-- Two pairs of ordinary windows. -/
theorem integral_four :
    (∫ σ, (field i j B f σ * field i j B g σ *
      conj (field i j B h σ * field i j B k σ)).re ∂ν.toMeasure) =
      ∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B, f u * g v * h x * k y * table i j ν {u,v} {x,y} := by
  have he := integral_expand (i := i) (j := j) (ν := ν) ((B ×ˢ B) ×ˢ (B ×ˢ B))
    (fun p : (Site × Site) × Site × Site => f p.1.1 * g p.1.2 * h p.2.1 * k p.2.2)
    (fun p => {p.1.1,p.1.2}) (fun p => {p.2.1,p.2.2})
    (F := fun σ => field i j B f σ * field i j B g σ *
      conj (field i j B h σ * field i j B k σ)) fun σ => ?_
  · simpa only [Finset.sum_product] using he
  rw [field_mul,field_mul,map_sum,Finset.sum_mul_sum,← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [labels,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_singleton,Multiset.prod_singleton,map_mul,Complex.conj_ofReal]
  push_cast
  ring

/-- A double label with a window against its image under a mirror. -/
theorem integral_mixed (a b : Site) :
    (∫ σ, (coord i j (σ a) ^ 2 * conj (field i j B f σ) *
      conj (coord i j (σ b) ^ 2 * conj (field i j B g σ))).re ∂ν.toMeasure) =
      ∑ p ∈ B ×ˢ B, f p.1 * g p.2 * table i j ν {a,a,p.2} {b,b,p.1} := by
  refine integral_expand _ (fun p : Site × Site => f p.1 * g p.2) (fun p : Site × Site => {a,a,p.2})
    (fun p : Site × Site => {b,b,p.1})
    fun σ => ?_
  have he : coord i j (σ a) ^ 2 * conj (field i j B f σ) *
      conj (coord i j (σ b) ^ 2 * conj (field i j B g σ)) =
      coord i j (σ a) ^ 2 * conj (coord i j (σ b)) ^ 2 *
        (conj (field i j B f σ) * field i j B g σ) := by
    simp only [map_mul,map_pow,Complex.conj_conj]
    ring
  rw [he]
  simp only [field,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul_sum]
  simp only [Finset.sum_product,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [labels,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_singleton,Multiset.prod_singleton]
  push_cast
  ring

/-- Two double labels. -/
theorem integral_double (a : Site) :
    (∫ σ, (coord i j (σ 0) ^ 2 * conj (coord i j (σ a) ^ 2)).re ∂ν.toMeasure) =
      charge i j 2 ν a := by
  have hc : Continuous fun σ : SpinConfiguration N =>
      coord i j (σ 0) ^ 2 * conj (coord i j (σ a) ^ 2) :=
    ((continuous_site i j 0).pow 2).mul
      (Complex.continuous_conj.comp ((continuous_site i j a).pow 2))
  simp only [charge,← map_pow]
  exact integral_re (integrable_of_continuous hc)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
