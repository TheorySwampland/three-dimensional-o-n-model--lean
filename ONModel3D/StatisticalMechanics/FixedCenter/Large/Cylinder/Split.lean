module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Chain
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Closed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An open column with a rotated middle part. Everything outside the
middle part enters two positive end functions, center-plane/tilt-cost.md,
lines 38–47 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
  (ρ : Measure X) [IsProbabilityMeasure ρ]


section General

variable {𝕜 : Type*} [RCLike 𝕜] (φ : ℕ → C(X, 𝕜)) (G : ℕ → C(X × X, 𝕜))

/-- Forward recursion from the first layer. -/
def head : ℕ → C(X, 𝕜)
  | 0 => 1
  | l + 1 => act ρ ((G l).comp ⟨Prod.swap, continuous_swap⟩) (head l * φ l)

theorem integral_head (l q : ℕ) :
    ∫ x, tail ρ φ G (l + q) 0 x ∂ρ = ∫ x, head ρ φ G l x * tail ρ φ G q l x ∂ρ := by
  induction l generalizing q with
  | zero =>
    rw [zero_add]
    exact integral_congr_ae (Eventually.of_forall fun x => (one_mul _).symm)
  | succ l ih =>
    rw [show l + 1 + q = l + (q + 1) by omega, ih]
    have hc : Continuous fun p : X × X =>
        head ρ φ G l p.1 * φ l p.1 * (G l (p.1, p.2) * tail ρ φ G q (l + 1) p.2) :=
      (((head ρ φ G l).continuous.mul (φ l).continuous).comp continuous_fst).mul
        ((G l).continuous.mul ((tail ρ φ G q (l + 1)).continuous.comp continuous_snd))
    calc
      ∫ x, head ρ φ G l x * tail ρ φ G (q + 1) l x ∂ρ =
          ∫ x, ∫ y, head ρ φ G l x * φ l x * (G l (x, y) * tail ρ φ G q (l + 1) y) ∂ρ ∂ρ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [integral_const_mul]
        change head ρ φ G l x * (φ l x * ∫ y, G l (x, y) * tail ρ φ G q (l + 1) y ∂ρ) = _
        ring
      _ = ∫ y, ∫ x, head ρ φ G l x * φ l x * (G l (x, y) * tail ρ φ G q (l + 1) y) ∂ρ ∂ρ :=
        integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        change _ = (∫ x, G l (x, y) * (head ρ φ G l x * φ l x) ∂ρ) * _
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        ring

variable {φ G}

theorem tail_middle {b g : C(X, 𝕜)} {K : C(X × X, 𝕜)} (q n : ℕ) (l : ℕ) (w : C(X, 𝕜))
    (hK : ∀ k, l ≤ k → k < l + (n + 1) → ∀ x y, b x * G k (x, y) * b y = K (x, y))
    (hφ : ∀ k, l < k → k < l + (n + 1) → φ k = b * b) (hw : φ l = w * (b * b))
    (hg : tail ρ φ G q (l + (n + 1)) = b * g) :
    tail ρ φ G (n + 1 + q) l = w * b * (act ρ K)^[n + 1] g := by
  have hs (l : ℕ) (w g' : C(X, 𝕜)) (hl : ∀ x y, b x * G l (x, y) * b y = K (x, y))
      (hw : φ l = w * (b * b)) : φ l * act ρ (G l) (b * g') = w * b * act ρ K g' := by
    ext x
    rw [hw]
    change w x * (b x * b x) * (∫ y, G l (x, y) * (b y * g' y) ∂ρ) =
      w x * b x * ∫ y, K (x, y) * g' y ∂ρ
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← hl x y]
    ring
  induction n generalizing l w with
  | zero =>
    rw [show 0 + 1 + q = q + 1 by omega]
    change φ l * act ρ (G l) (tail ρ φ G q (l + 1)) = _
    rw [show l + (0 + 1) = l + 1 by omega] at hg
    rw [hg]
    exact hs l w g (hK l le_rfl (by omega)) hw
  | succ n ih =>
    rw [show n + 1 + 1 + q = n + 1 + q + 1 by omega]
    change φ l * act ρ (G l) (tail ρ φ G (n + 1 + q) (l + 1)) = _
    have h1 := ih (l + 1) 1 (fun k h1 h2 => hK k (by omega) (by omega))
      (fun k h1 h2 => hφ k (by omega) (by omega))
      (by rw [one_mul]; exact hφ (l + 1) (by omega) (by omega))
      (by rw [show l + 1 + (n + 1) = l + (n + 1 + 1) by omega]; exact hg)
    rw [h1, one_mul, hs l w _ (hK l le_rfl (by omega)) hw, Function.iterate_succ_apply' (act ρ K) (n + 1)]

end General

section Real

variable {ρ} {φ : ℕ → C(X, ℝ)} {G : ℕ → C(X × X, ℝ)} {φ' : ℕ → C(X, ℂ)} {G' : ℕ → C(X × X, ℂ)}

theorem tail_pos (hφ : ∀ k x, 0 < φ k x) (hG : ∀ k p, 0 < G k p) (n l : ℕ) (x : X) :
    0 < tail ρ φ G n l x := by
  induction n generalizing l x with
  | zero => exact hφ l x
  | succ n ih =>
    refine mul_pos (hφ l x) ?_
    have hc : Continuous fun y => G l (x, y) * tail ρ φ G n (l + 1) y :=
      ((G l).continuous.comp (continuous_const.prodMk continuous_id)).mul
        (tail ρ φ G n (l + 1)).continuous
    exact (integral_pos_iff_support_of_nonneg
      (fun y => (mul_pos (hG _ _) (ih _ _)).le)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr (by
        rw [Set.eq_univ_of_forall (s := Function.support _)
          (fun y => (mul_pos (hG _ _) (ih _ _)).ne'), measure_univ]
        exact zero_lt_one)

theorem head_nonneg (hφ : ∀ k x, 0 < φ k x) (hG : ∀ k p, 0 < G k p) (l : ℕ) (x : X) :
    0 ≤ head ρ φ G l x := by
  induction l generalizing x with
  | zero => exact zero_le_one
  | succ l ih =>
    exact integral_nonneg fun y => mul_nonneg (hG _ _).le (mul_nonneg (ih y) (hφ _ _).le)

theorem tail_ofReal (l₀ : ℕ) (hφ : ∀ k x, φ' k x = (φ k x : ℂ))
    (hG : ∀ k, l₀ ≤ k → ∀ p, G' k p = (G k p : ℂ)) (n l : ℕ) (hl : l₀ ≤ l) (x : X) :
    tail ρ φ' G' n l x = (tail ρ φ G n l x : ℂ) := by
  induction n generalizing l x with
  | zero => exact hφ l x
  | succ n ih =>
    change φ' l x * (∫ y, G' l (x, y) * tail ρ φ' G' n (l + 1) y ∂ρ) =
      ((φ l x * ∫ y, G l (x, y) * tail ρ φ G n (l + 1) y ∂ρ : ℝ) : ℂ)
    rw [Complex.ofReal_mul, ← integral_complex_ofReal, hφ]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ih (l + 1) (by omega), hG l hl, Complex.ofReal_mul]

theorem head_ofReal (hφ : ∀ k x, φ' k x = (φ k x : ℂ)) (l : ℕ)
    (hG : ∀ k, k < l → ∀ p, G' k p = (G k p : ℂ)) (x : X) :
    head ρ φ' G' l x = (head ρ φ G l x : ℂ) := by
  induction l generalizing x with
  | zero => exact Complex.ofReal_one.symm
  | succ l ih =>
    change (∫ y, G' l (y, x) * (head ρ φ' G' l y * φ' l y) ∂ρ) =
      ((∫ y, G l (y, x) * (head ρ φ G l y * φ l y) ∂ρ : ℝ) : ℂ)
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ih (fun k hk => hG k (by omega)), hG l (by omega), hφ, Complex.ofReal_mul,
      Complex.ofReal_mul]

/-- The rotated open column is bounded by the unrotated one. -/
theorem chain_le {b w : C(X, ℝ)} {K : C(X × X, ℝ)} {L : C(X × X, ℂ)} {c₀ c₁ c₂ Γ : ℝ}
    (hφ : ∀ k x, 0 < φ k x) (hG : ∀ k p, 0 < G k p) (hb : ∀ x, 0 < b x) (hw : ∀ x, 0 ≤ w x)
    (hφ' : ∀ k x, φ' k x = (φ k x : ℂ)) (m r q : ℕ)
    (hlow : ∀ k, k < m → ∀ p, G' k p = (G k p : ℂ))
    (hhigh : ∀ k, m + (r + 2) ≤ k → ∀ p, G' k p = (G k p : ℂ))
    (hK' : ∀ k, m ≤ k → k < m + (r + 2) → ∀ x y, b x * G k (x, y) * b y = K (x, y))
    (hL' : ∀ k, m ≤ k → k < m + (r + 2) → ∀ x y,
      (b x : ℂ) * G' k (x, y) * (b y : ℂ) = L (x, y))
    (hmid : ∀ k, m < k → k < m + (r + 2) → φ k = b * b) (hfirst : φ m = w * (b * b))
    (hK : Hermitian K) (hc : 0 < c₀) (h0 : ∀ z, c₀ ≤ K z) (h1 : ∀ z, K z ≤ c₁)
    (hL : Hermitian L) (h2 : ∀ z, ‖L z‖ ≤ c₂) {k J : ℕ} (hk : 0 < k) (hJ : J + 1 = k * (r + 1))
    (hΓ : 0 ≤ Γ)
    (hs : square ρ (power ρ L J) ≤ Γ^(2 * (J + 1)) * square ρ (power ρ K J)) :
    ‖∫ x, tail ρ φ' G' (m + (r + 2 + q)) 0 x ∂ρ‖ ≤
      (c₂ / c₀)^2 * (c₁ / c₀)^2 * Γ^r * ∫ x, tail ρ φ G (m + (r + 2 + q)) 0 x ∂ρ := by
  let e := m + (r + 2)
  let g : C(X, ℝ) := ⟨fun x => tail ρ φ G q e x / b x,
    (tail ρ φ G q e).continuous.div b.continuous fun x => (hb x).ne'⟩
  have hg0 (x : X) : 0 ≤ g x := (div_pos (tail_pos hφ hG q e x) (hb x)).le
  have hg : tail ρ φ G q e = b * g := by
    ext x
    exact (mul_div_cancel₀ _ (hb x).ne').symm
  let f : C(X, ℝ) := head ρ φ G m * (w * b)
  have hf0 (x : X) : 0 ≤ f x :=
    mul_nonneg (head_nonneg hφ hG m x) (mul_nonneg (hw x) (hb x).le)
  have hreal : ∫ x, tail ρ φ G (m + (r + 2 + q)) 0 x ∂ρ =
      ∫ x, f x * (act ρ K)^[r + 2] g x ∂ρ := by
    rw [integral_head, tail_middle ρ q (r + 1) m w hK' hmid hfirst hg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change head ρ φ G m x * (w x * b x * _) = head ρ φ G m x * (w x * b x) * _
    ring
  have hcomplex : ∫ x, tail ρ φ' G' (m + (r + 2 + q)) 0 x ∂ρ =
      ∫ x, (f x : ℂ) * (act ρ L)^[r + 2] (lift g) x ∂ρ := by
    have hg' : tail ρ φ' G' q (m + (r + 1 + 1)) = lift b * lift g := by
      ext x
      rw [tail_ofReal e hφ' hhigh q _ le_rfl]
      change ((tail ρ φ G q e x : ℝ) : ℂ) = (b x : ℂ) * (g x : ℂ)
      rw [hg, ContinuousMap.mul_apply, Complex.ofReal_mul]
    have hm' (k : ℕ) (h3 : m < k) (h4 : k < m + (r + 1 + 1)) : φ' k = lift b * lift b := by
      ext x
      rw [hφ', hmid k h3 h4]
      exact Complex.ofReal_mul _ _
    have hf' : φ' m = lift w * (lift b * lift b) := by
      ext x
      rw [hφ', hfirst]
      change ((w x * (b x * b x) : ℝ) : ℂ) = (w x : ℂ) * ((b x : ℂ) * (b x : ℂ))
      push_cast
      rfl
    rw [integral_head, tail_middle ρ q (r + 1) m (lift w) hL' hm' hf' hg']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [head_ofReal hφ' m hlow]
    change (head ρ φ G m x : ℂ) * ((w x : ℂ) * (b x : ℂ) * _) =
      ((head ρ φ G m x * (w x * b x) : ℝ) : ℂ) * _
    push_cast
    ring
  rw [hreal, hcomplex]
  exact pair_le hK hc h0 h1 hL h2 hk hJ hΓ hs hf0 hg0

end Real

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
