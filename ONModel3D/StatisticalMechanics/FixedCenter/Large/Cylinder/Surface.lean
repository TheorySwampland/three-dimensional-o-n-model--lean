module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Tilt
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The mixed derivative of the pressure in the two surface fields of a free
column, center-plane/tilt-cost.md, lines 9–15 and 84–110. The constant is
common to all fields and extensions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange indicator pressure)
open QuantumFieldTheory.SpinField.Critical.AngularCharge
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {N : ℕ+} {i j : Fin N}


theorem combination_field (h : i ≠ j) {I : Type} [Fintype I] {f : I → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Combination h (fun σ : I → Spin N => (projection f i σ : ℂ)) := by
  have hs : Combination h (fun σ : I → Spin N => ∑ x, (((f x / 2 : ℝ) : ℂ) * coord i j (σ x) +
      ((f x / 2 : ℝ) : ℂ) * conj (coord i j (σ x)))) :=
    Combination.sum _ fun x _ => (Combination.term (Term.positive h x)
      (div_nonneg (hf x) zero_le_two)).add (Combination.term (Term.positive h x).conjugate
        (div_nonneg (hf x) zero_le_two))
  refine (congrArg (Combination h) (funext fun σ => ?_)).mp hs
  simp only [projection, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [coord, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem ratio_pos (h : i ≠ j) {I E : Type} [Fintype I] [Fintype E] (u v : E → I) {J : E → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {f : I → ℝ} (hf : ∀ x, 0 ≤ f x) (a : E → ℝ) :
    0 < ratio u v J i j (fun σ => exchange u v J σ + projection f i σ) a := by
  have hc : Continuous fun σ : I → Spin N => exchange u v J σ + projection f i σ :=
    (LayerBridge.Capacity.continuous_exchange u v J N).add (continuous_projection f i)
  have hm := integral_exp_mono (Combination.zero (T := I) h)
    ((combination_total h u v hJ a).add (combination_field h hf))
  refine div_pos ?_ (LeeYang.partition_pos hc)
  have h1 := (Complex.le_def.mp hm).1
  simp only [Complex.exp_zero, integral_const, probReal_univ, one_smul, Complex.one_re,
    zero_add] at h1
  refine zero_lt_one.trans_le (h1.trans_eq (congrArg Complex.re (integral_congr_ae
    (Eventually.of_forall fun σ => ?_))))
  dsimp only
  rw [total_eq, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- An angle equal to one before the first marked layer and to zero after the second. -/
def ramp (m n l : ℕ) : ℝ := if l ≤ m then 1 else if m + n ≤ l then 0 else ((m + n - l : ℕ) : ℝ) / n

theorem ramp_sub {m n : ℕ} (hn : 0 < n) (l : ℕ) :
    ramp m n l - ramp m n (l + 1) = if m ≤ l ∧ l < m + n then 1 / (n : ℝ) else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold ramp
  by_cases h1 : l + 1 ≤ m
  · rw [ite_eq_left (by omega : l ≤ m), ite_eq_left h1, sub_self, ite_eq_right (by omega)]
  by_cases h2 : m + n ≤ l
  · rw [ite_eq_right (by omega : ¬ l ≤ m), ite_eq_left h2, ite_eq_right h1,
      ite_eq_left (by omega : m + n ≤ l + 1), sub_self, ite_eq_right (by omega)]
  rw [ite_eq_left (⟨by omega, by omega⟩ : m ≤ l ∧ l < m + n), ite_eq_right h1]
  have h3 : (if l ≤ m then (1 : ℝ) else if m + n ≤ l then 0 else ((m + n - l : ℕ) : ℝ) / n) =
      ((m + n - l : ℕ) : ℝ) / n := by
    by_cases h4 : l ≤ m
    · rw [ite_eq_left h4, show m + n - l = n by omega, div_self hn']
    · rw [ite_eq_right h4, ite_eq_right h2]
  have h5 : (if m + n ≤ l + 1 then (0 : ℝ) else ((m + n - (l + 1) : ℕ) : ℝ) / n) =
      ((m + n - (l + 1) : ℕ) : ℝ) / n := by
    by_cases h4 : m + n ≤ l + 1
    · rw [ite_eq_left h4, show m + n - (l + 1) = 0 by omega, Nat.cast_zero, zero_div]
    · rw [ite_eq_right h4]
  rw [h3, h5, ← sub_div, show m + n - l = m + n - (l + 1) + 1 by omega]
  push_cast
  ring

section Section

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq B] {u v : E → B}
  {β a : ℝ} {p r m n h : ℕ} {t s : ℝ}

omit [Fintype B] [Fintype E] [DecidableEq B] in
theorem active_nonneg (hβ : 0 ≤ β) (e : (Fin (h + 1) × E) ⊕ (Fin h × B)) :
    0 ≤ active h β p r e := by
  rcases e with e | e
  · exact ite_nonneg hβ le_rfl
  · exact ite_nonneg hβ le_rfl

omit [Fintype B] in
theorem indicator_nonneg (S : Finset (Fin (h + 1) × B)) (x) : 0 ≤ indicator S x :=
  ite_nonneg zero_le_one le_rfl

/-- The angular curvature of the two surface fields. -/
theorem transverse_le (hq : QuadraticLower N i j) (hij : i ≠ j) (hβ : 0 ≤ β) (ha : 0 < a)
    (hn : 0 < n) (ht : 0 ≤ t) (hs : 0 ≤ s) {c : ℝ}
    (hr : ratio (source u h) (sink v h) (active h β p r) i j (energy u v h β p r m n i t s)
      (rotation h a m n) ≤ Real.exp c) :
    t * s * covariance (energy u v h β p r m n i t s) (projection (indicator (layer B h m)) j)
      (projection (indicator (layer B h (m + n))) j) ≤ 2 * c / (n * a)^2 := by
  let S := indicator (layer B h m)
  let T := indicator (layer B h (m + n))
  let R (x : Fin (h + 1) × B) : ℝ := ramp m n x.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS (x : Fin (h + 1) × B) : R x * S x = S x := by
    unfold R S indicator layer
    split
    · next hx =>
      rw [(Finset.mem_filter.mp hx).2, ramp, ite_eq_left le_rfl, one_mul]
    · rw [mul_zero]
  have hT (x : Fin (h + 1) × B) : R x * T x = 0 := by
    unfold R T indicator layer
    split
    · next hx =>
      rw [(Finset.mem_filter.mp hx).2, ramp, ite_eq_right (by omega), ite_eq_left le_rfl, zero_mul]
    · rw [mul_zero]
  have he (e : (Fin (h + 1) × E) ⊕ (Fin h × B)) :
      active h β p r e * (R (source u h e) - R (sink v h e)) =
        active h β p r e * (1 / (n * a) * rotation h a m n e) := by
    rcases e with e | e
    · change _ * (ramp m n e.1 - ramp m n e.1) = _ * (1 / (n * a) * 0)
      rw [sub_self, mul_zero, mul_zero, mul_zero]
    · change _ * (ramp m n e.1 - ramp m n (e.1 + 1)) = _ * (1 / (n * a) * across a m (m + n) e.1)
      rw [ramp_sub hn, across]
      congr 1
      split
      · field_simp
      · rw [mul_zero]
  have hcov := covariance_eq (N := N) (source u h) (sink v h) (active h β p r) hij hS hT he t s
  have hf (x : Fin (h + 1) × B) : 0 ≤ t * S x + s * T x :=
    add_nonneg (mul_nonneg ht (indicator_nonneg _ x)) (mul_nonneg hs (indicator_nonneg _ x))
  have hH : energy (N := N) u v h β p r m n i t s =
      fun σ => exchange (source u h) (sink v h) (active h β p r) σ +
        projection (fun x => t * S x + s * T x) i σ := by
    funext σ
    simp only [energy, LayerBridge.Capacity.field, projection, Pi.zero_apply, add_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc, S, T]
  have hq' := hq (source u h) (sink v h) (active h β p r) (fun x => t * S x + s * T x)
    (rotation h a m n) (active_nonneg hβ) hf
  have hp := ratio_pos (N := N) hij (source u h) (sink v h) (active_nonneg (p := p) (r := r) hβ) hf
    (rotation h a m n)
  rw [← hH] at hq' hp
  have hg : gain (source u h) (sink v h) (active h β p r) i j (energy u v h β p r m n i t s)
      (rotation h a m n) ≤ c := (Real.log_le_iff_le_exp hp).mpr hr
  change t * s * covariance (LayerBridge.Capacity.field (source u h) (sink v h) (active h β p r) i S T
    t s 0) (projection S j) (projection T j) ≤ _
  rw [hcov, one_div, inv_pow, inv_mul_eq_div]
  have h3 : curvature (source u h) (sink v h) (active h β p r) i j
      (energy u v h β p r m n i t s) (rotation h a m n) ≤ 2 * c := by
    linarith only [hq'.trans hg]
  exact div_le_div_of_nonneg_right h3 (sq_nonneg _)

/-- The covariance along the fields is at most the transverse one. -/
theorem abs_covariance_le (hij : i ≠ j) (hβ : 0 ≤ β) :
    |covariance (energy u v h β p r m n i t s) (projection (indicator (layer B h m)) i)
      (projection (indicator (layer B h (m + n))) i)| ≤
        covariance (energy u v h β p r m n i t s) (projection (indicator (layer B h m)) j)
          (projection (indicator (layer B h (m + n))) j) :=
  (LayerBridge.Capacity.admit_field (N := N) (source u h) (sink v h)
    (active_nonneg (p := p) (r := r) hβ) hij.symm (indicator (layer B h m))
      (indicator (layer B h (m + n))) t s
        (LayerBridge.Capacity.allowed_zero j)).abs_covariance_le hij.symm
          (indicator_nonneg (layer B h m)) (indicator_nonneg (layer B h (m + n)))

omit [DecidableEq B] in
theorem card_layer {l : ℕ} (hl : l ≤ h) : (layer B h l).card = Fintype.card B := by
  have he : layer B h l = Finset.univ.map ⟨fun b : B => ((⟨l, by omega⟩ : Fin (h + 1)), b),
      fun _ _ hb => (Prod.mk.inj hb).2⟩ := by
    ext ⟨x, b⟩
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx => ⟨b, Prod.ext (Fin.ext hx.symm) rfl⟩,
      fun ⟨c, hc⟩ => (congrArg (fun z => (z.1 : ℕ)) hc).symm⟩
  rw [he, Finset.card_map, Finset.card_univ]

/-- The alternating sum of the pressure over a square of surface fields. -/
theorem pressure_le (hq : QuadraticLower N i j) (hij : i ≠ j) (hβ : 0 ≤ β) (ha : 0 < a)
    (hn : 0 < n) (hh : m + n ≤ h) {c : ℝ}
    (hr : ∀ t s : ℝ, 0 < t → 0 < s → ratio (source u h) (sink v h) (active h β p r) i j
      (energy u v h β p r m n i t s) (rotation h a m n) ≤ Real.exp c)
    {l M : ℝ} (hl : 0 < l) (hM : l ≤ M) :
    let P := pressure (N := N) (source u h) (sink v h) (active h β p r) i
      (indicator (layer B h m)) (indicator (layer B h (m + n))) 0
    |P 0 0 + P M M - P l M - P M l| ≤
      2 * c / (n * a)^2 * (Real.log M - Real.log l)^2 + Fintype.card B * (l + l) := by
  refine LayerBridge.Capacity.pressure_rectangle (source u h) (sink v h) (active h β p r) i
    ?_ ?_ continuous_const (fun t s ht hs => ?_) hl hM
  · rw [LayerBridge.Capacity.indicator_abs_sum, card_layer (by omega)]
  · rw [LayerBridge.Capacity.indicator_abs_sum, card_layer hh]
  · exact (mul_le_mul_of_nonneg_left (abs_covariance_le hij hβ) (mul_nonneg ht.le hs.le)).trans
      (transverse_le hq hij hβ ha hn ht.le hs.le (hr t s ht hs))

end Section

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
