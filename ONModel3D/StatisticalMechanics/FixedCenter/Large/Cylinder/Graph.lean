module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Edge
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Slope
import Mathlib.Probability.ProductMeasure

/-! Twisted integrals on graphs with nonnegative couplings. The integral
increases with the set of edges, and it is a power on disjoint copies,
continuity/density-energy.md, lines 41–60 and 90–105 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.AngularCharge
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N}


theorem combination_edge (h : i ≠ j) {T : Type} (x y : T) (a : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Combination h (fun η : T → Spin N => (c : ℂ) * edge i j a (η x) (η y)) := by
  have hs : Combination h (fun η : T → Spin N => ∑ k ∈ (Finset.univ.erase i).erase j,
      (c : ℂ) * (((η x).val k : ℂ) * ((η y).val k : ℂ))) := by
    refine Combination.sum _ fun k hk => Combination.term ?_ hc
    obtain ⟨hj, hi⟩ := Finset.mem_erase.mp hk
    have hi' := (Finset.mem_erase.mp hi).1
    exact (Term.other h x hi' hj).mul (Term.other h y hi' hj)
  have h1 := Combination.term (((Term.positive h x).conjugate).mul (Term.positive h y))
    (mul_nonneg hc (div_nonneg (Real.exp_pos a).le zero_le_two))
  have h2 := Combination.term ((Term.positive h x).mul (Term.positive h y).conjugate)
    (mul_nonneg hc (div_nonneg (Real.exp_pos (-a)).le zero_le_two))
  have he := (hs.add h1).add h2
  refine (congrArg (Combination h) (funext fun η => ?_)).mp he
  rw [edge_expand h, ← Finset.mul_sum]
  push_cast
  ring

variable {I E : Type} [Fintype E]

/-- The exchange energy with an imaginary rotation on every edge. -/
def total (i j : Fin N) (u v : E → I) (J a : E → ℝ) (σ : I → Spin N) : ℂ :=
  ∑ e, (J e : ℂ) * edge i j (a e) (σ (u e)) (σ (v e))

theorem combination_total (h : i ≠ j) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (a : E → ℝ) : Combination h (total i j u v J a) :=
  Combination.sum _ fun e _ => combination_edge h (u e) (v e) (a e) (hJ e)

theorem total_eq (u v : E → I) (J a : E → ℝ) (σ : I → Spin N) :
    total i j u v J a σ = twist u v J i j a σ + (exchange u v J σ : ℂ) := by
  unfold total twist exchange edge
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem total_zero (u v : E → I) (J : E → ℝ) (σ : I → Spin N) :
    total i j u v J (fun _ => 0) σ = (exchange u v J σ : ℂ) := by
  simp only [total, edge_zero, exchange]
  push_cast
  rfl

theorem continuous_total (h : i ≠ j) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (a : E → ℝ) : Continuous (total i j u v J a) := (combination_total h u v hJ a).continuous

variable [Fintype I]

def twisted (i j : Fin N) (u v : E → I) (J a : E → ℝ) : ℝ :=
  (∫ σ, Complex.exp (total i j u v J a σ) ∂prior I N).re

theorem twisted_zero (i j : Fin N) (u v : E → I) (J : E → ℝ) :
    twisted i j u v J (fun _ => 0) = partition (exchange (N := N) u v J) := by
  unfold twisted partition
  simp only [total_zero, ← Complex.ofReal_exp]
  rw [integral_complex_ofReal, Complex.ofReal_re]

theorem ratio_eq (i j : Fin N) (u v : E → I) (J a : E → ℝ) :
    ratio u v J i j (exchange u v J) a =
      twisted i j u v J a / partition (exchange (N := N) u v J) := by
  unfold ratio twisted
  simp only [total_eq, Complex.exp_add, Complex.ofReal_exp]

theorem integral_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (F : (A → Spin N) → ℂ) :
    (∫ η : B → Spin N, F (η ∘ e) ∂prior B N) = ∫ η, F η ∂prior A N := by
  have h := measurePreserving_piCongrLeft (fun _ : A => sphereLaw N) e.symm
  refine Eq.trans ?_ (h.integral_comp' F)
  apply integral_congr_ae
  filter_upwards with η
  apply congrArg F
  funext a
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin N)
    e.symm η (e a)).symm

variable {I' E' : Type} [Fintype I'] [Fintype E'] {u v : E → I} {u' v' : E' → I'}
  {J a : E → ℝ} {J' a' : E' → ℝ}

omit [Fintype I] [Fintype I'] in
private theorem total_split (e : I ≃ I') (ι : E → E') [DecidablePred (· ∈ Set.range ι)]
    (hι : Function.Injective ι)
    (hu : ∀ x, u' (ι x) = e (u x)) (hv : ∀ x, v' (ι x) = e (v x))
    (hJ : ∀ x, J' (ι x) = J x) (ha : ∀ x, a' (ι x) = a x) (σ : I' → Spin N) :
    total i j u' v' J' a' σ = total i j u v J a (σ ∘ e) +
      ∑ x ∈ Finset.univ.filter (· ∉ Set.range ι), (J' x : ℂ) * edge i j (a' x) (σ (u' x)) (σ (v' x)) := by
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E') (· ∈ Set.range ι)
    (fun x => (J' x : ℂ) * edge i j (a' x) (σ (u' x)) (σ (v' x)))
  rw [total, ← hs]
  congr 1
  have hr : Finset.univ.filter (· ∈ Set.range ι) = Finset.univ.map ⟨ι, hι⟩ := by
    ext x
    simp
  rw [hr, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, hu, hv, hJ, ha, total, Function.comp_apply]

/-- A graph embedded with some additional edges has a larger twisted integral. -/
theorem twisted_le (h : i ≠ j) (hJ' : ∀ x, 0 ≤ J' x) (hJ0 : ∀ x, 0 ≤ J x) (e : I ≃ I')
    (ι : E → E') (hι : Function.Injective ι)
    (hu : ∀ x, u' (ι x) = e (u x)) (hv : ∀ x, v' (ι x) = e (v x))
    (hJ : ∀ x, J' (ι x) = J x) (ha : ∀ x, a' (ι x) = a x) :
    twisted i j u v J a ≤ twisted i j u' v' J' a' := by
  classical
  let G (σ : I' → Spin N) : ℂ :=
    ∑ x ∈ Finset.univ.filter (· ∉ Set.range ι), (J' x : ℂ) * edge i j (a' x) (σ (u' x)) (σ (v' x))
  have hG : Combination h G :=
    Combination.sum _ fun x _ => combination_edge h (u' x) (v' x) (a' x) (hJ' x)
  have hF : Combination h (fun σ : I' → Spin N => total i j u v J a (σ ∘ e)) :=
    Combination.sum _ fun x _ => combination_edge h (e (u x)) (e (v x)) (a x) (hJ0 x)
  have hm := integral_exp_mono hF hG
  have he := integral_reindex e (fun σ : I → Spin N => Complex.exp (total i j u v J a σ))
  rw [he] at hm
  refine (Complex.le_def.mp hm).1.trans_eq ?_
  unfold twisted G
  simp only [total_split e ι hι hu hv hJ ha]

/-- The untwisted partition function changes by at most the added coupling. -/
theorem partition_le (hJ' : ∀ x, 0 ≤ J' x) (e : I ≃ I')
    (ι : E → E') (hι : Function.Injective ι)
    (hu : ∀ x, u' (ι x) = e (u x)) (hv : ∀ x, v' (ι x) = e (v x))
    (hJ : ∀ x, J' (ι x) = J x) {c : ℝ}
    (hc : (∑ x, J' x) - ∑ x, J x ≤ c) :
    partition (exchange (N := N) u' v' J') ≤
      Real.exp c * partition (exchange (N := N) u v J) := by
  classical
  have hp (s t : Spin N) : ⟪s.val, t.val⟫_ℝ ≤ 1 := by
    have h0 := real_inner_le_norm s.val t.val
    rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h0
  have hr : Finset.univ.filter (· ∈ Set.range ι) = Finset.univ.map ⟨ι, hι⟩ := by
    ext x
    simp
  have hsum (f : E' → ℝ) : ∑ x, f x = (∑ x, f (ι x)) +
      ∑ x ∈ Finset.univ.filter (· ∉ Set.range ι), f x := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E') (· ∈ Set.range ι), hr,
      Finset.sum_map]
    rfl
  have hb (σ : I' → Spin N) : exchange u' v' J' σ ≤ c + exchange u v J (σ ∘ e) := by
    rw [exchange, hsum]
    have h1 : ∑ x ∈ Finset.univ.filter (· ∉ Set.range ι),
        J' x * ⟪(σ (u' x)).val, (σ (v' x)).val⟫_ℝ ≤ c := by
      refine (Finset.sum_le_sum fun x _ =>
        (mul_le_mul_of_nonneg_left (hp _ _) (hJ' x)).trans_eq (mul_one _)).trans ?_
      have h2 := hsum J'
      simp only [hJ] at h2
      linarith only [h2, hc]
    simp only [hu, hv, hJ, exchange, Function.comp_apply]
    linarith only [h1]
  have hcont : Continuous (exchange (N := N) u v J) :=
    LayerBridge.Capacity.continuous_exchange u v J N
  have hcont' : Continuous (exchange (N := N) u' v' J') :=
    LayerBridge.Capacity.continuous_exchange u' v' J' N
  have hq : Continuous fun σ : I' → Spin N => σ ∘ e :=
    continuous_pi fun x => continuous_apply (e x)
  have he := integral_spinProduct_reindex (N := N) e (fun σ => Real.exp (exchange u v J σ))
  unfold partition
  refine le_trans (integral_mono (hcont'.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((((hcont.comp hq).rexp.const_mul (Real.exp c)).integrable_of_hasCompactSupport
      (.of_compactSpace _))) fun σ => ?_) ?_
  · change Real.exp _ ≤ Real.exp c * Real.exp _
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hb σ)
  · refine (integral_const_mul (Real.exp c) _).trans_le ?_
    exact le_of_eq (congrArg (Real.exp c * ·) he)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
