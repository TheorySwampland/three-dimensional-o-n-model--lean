module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Expansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Remove one ferromagnetic bond of one coordinate from a correlation on a
finite torus, non-gaussianity/twoplane/current.md (2). Given all absolute values
the bond carries `cosh` or `sinh`, according to its parity, and each part
is compared separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {V B : Type} {X Y : (V → Spin N) → ℝ} {β : ℝ}

/-- Change the sign of every coordinate marked by `ε`. -/
def reflect (ε : V → Fin N → Bool) : (V → Spin N) ≃ₜ (V → Spin N) :=
  Homeomorph.piCongrRight fun x => rotateSpin (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if ε x i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem reflect_apply (ε : V → Fin N → Bool) (η : V → Spin N) (x : V) (i : Fin N) :
    (reflect ε η x).val i = if ε x i then -(η x).val i else (η x).val i := by
  change (if ε x i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
    ((η x).val i) = _
  split <;> rfl

/-- An observable with a definite parity in every coordinate, nonnegative
where all coordinates are nonnegative. -/
structure Tame (X : (V → Spin N) → ℝ) : Prop where
  continuous : Continuous X
  parity : ∀ ε, (∀ η, X (reflect ε η) = X η) ∨ ∀ η, X (reflect ε η) = -X η
  nonneg : ∀ η, (∀ x i, 0 ≤ (η x).val i) → 0 ≤ X η

theorem Tame.mul (hX : Tame X) (hY : Tame Y) : Tame fun η => X η * Y η where
  continuous := hX.continuous.mul hY.continuous
  parity ε := by
    rcases hX.parity ε with h | h <;> rcases hY.parity ε with g | g <;> simp [h,g]
  nonneg η h := mul_nonneg (hX.nonneg η h) (hY.nonneg η h)

theorem Tame.one : Tame fun _ : V → Spin N => (1 : ℝ) :=
  ⟨continuous_const,fun _ => .inl fun _ => rfl,fun _ _ => zero_le_one⟩

theorem continuous_label (x : V) (i : Fin N) : Continuous fun η : V → Spin N => (η x).val i :=
  (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem Tame.label (x : V) (i : Fin N) : Tame fun η : V → Spin N => (η x).val i where
  continuous := continuous_label x i
  parity ε := by
    simp only [reflect_apply]
    cases ε x i <;> simp
  nonneg _ h := h x i

/-- The product of a list of coordinates. -/
def read (w : List (V × Fin N)) (η : V → Spin N) : ℝ := (w.map fun a => (η a.1).val a.2).prod

@[simp] theorem read_nil (η : V → Spin N) : read [] η = 1 := rfl

@[simp] theorem read_cons (a : V × Fin N) (w : List (V × Fin N)) (η : V → Spin N) :
    read (a :: w) η = (η a.1).val a.2 * read w η := by simp [read]

theorem Tame.read (w : List (V × Fin N)) : Tame (Current.read w) := by
  induction w with
  | nil => exact .one
  | cons a w ih =>
    rw [funext (read_cons a w)]
    exact (Tame.label a.1 a.2).mul ih

theorem Tame.comp (hX : Tame X) (hb : ∀ η, X η ≤ 1) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : (∀ t, f (-t) = f t) ∨ ∀ t, f (-t) = -f t) (hn : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t) :
    Tame fun η => f (X η) where
  continuous := hf.comp hX.continuous
  parity ε := by
    rcases hX.parity ε with h | h <;> rcases hp with g | g <;> simp [h,g]
  nonneg η h := hn _ (hX.nonneg η h) (hb η)

theorem label_abs_le (s : Spin N) (i : Fin N) : |s.val i| ≤ 1 :=
  (PiLp.norm_apply_le s.val i).trans_eq (mem_sphere_zero_iff_norm.mp s.property)

variable [Fintype V]

theorem Tame.integral_nonneg (hX : Tame X) : 0 ≤ ∫ η, X η ∂spinProduct N V := by
  by_cases h : ∀ η, 0 ≤ X η
  · exact MeasureTheory.integral_nonneg h
  push Not at h
  obtain ⟨ξ,hξ⟩ := h
  let ε (x : V) (i : Fin N) : Bool := decide ((ξ x).val i < 0)
  have hr : MeasurePreserving (reflect ε) (spinProduct N V) (spinProduct N V) :=
    measurePreserving_pi (fun _ : V => sphereLaw N) (fun _ => sphereLaw N)
      (fun x => rotateSpin_measurePreserving _)
  have hp : 0 ≤ X (reflect ε ξ) := hX.nonneg _ fun x i => by
    rw [reflect_apply]
    by_cases hs : (ξ x).val i < 0
    · simpa [ε,hs] using hs.le
    · simpa [ε,hs] using not_lt.mp hs
  have ht := hr.integral_comp (reflect ε).measurableEmbedding X
  rcases hX.parity ε with h | h
  · exact absurd (h ξ ▸ hp) hξ.not_ge
  · simp only [h,integral_neg] at ht
    exact (eq_zero_of_neg_eq ht).ge

theorem Tame.integral_exp_nonneg [Fintype B] (hX : Tame X) (u v : B → V) (c : B → Fin N)
    {J : B → ℝ} (hJ : ∀ b, 0 ≤ J b) {G : (V → Spin N) → ℝ}
    (h : ∀ η, G η = ∑ b, J b * ((η (u b)).val (c b) * (η (v b)).val (c b))) :
    0 ≤ ∫ η, X η * Real.exp (G η) ∂spinProduct N V := by
  have hG : Continuous G := by
    rw [funext h]
    exact continuous_finsetSum _ fun b _ => continuous_const.mul
      ((continuous_label _ _).mul (continuous_label _ _))
  refine QuantumFieldTheory.SpinField.Critical.integral_mul_exp_nonneg hX.continuous hG fun k => ?_
  induction k generalizing X with
  | zero => simpa only [pow_zero,mul_one] using hX.integral_nonneg
  | succ k ih =>
    let A (b : B) (η : V → Spin N) :=
      X η * ((η (u b)).val (c b) * (η (v b)).val (c b))
    have hA (b : B) : Tame (A b) := hX.mul ((Tame.label _ _).mul (Tame.label _ _))
    have he (η : V → Spin N) : X η * G η ^ (k+1) = ∑ b, J b * (A b η * G η ^ k) := by
      rw [pow_succ',← mul_assoc,h η,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [he]
    have hi (b : B) : Integrable (fun η => J b * (A b η * G η ^ k)) (spinProduct N V) :=
      (continuous_const.mul ((hA b).continuous.mul (hG.pow k))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_finsetSum _ fun b _ => hi b]
    refine Finset.sum_nonneg fun b _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (hJ b) (ih (hA b))

theorem mul_cosh_le {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    b * t * Real.cosh (b*t) ≤ (1+b) * Real.sinh (b*t) := by
  have hv : 0 ≤ b*t := mul_nonneg hb ht
  have hs := Real.self_le_sinh_iff.mpr hv
  have he : b*t * (Real.cosh (b*t) - Real.sinh (b*t)) ≤ b*t := by
    rw [Real.cosh_sub_sinh]
    exact mul_le_of_le_one_right hv (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
  have hm := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb h1) (Real.sinh_nonneg_iff.mpr hv)
  linarith

variable [AddCommGroup V]

/-- The product of the coordinates `a` at the two ends of a bond. -/
def link (p : Site →+ V) (e : V × Fin 3) (a : Fin N) (η : V → Spin N) : ℝ :=
  (η e.1).val a * (η (e.1 + p (Pi.single e.2 1))).val a

/-- A bond insertion of either sign costs at most `(1 + β) / β`. -/
theorem torus_link (hβ : 0 ≤ β) (p : Site →+ V) (hX : Tame X) (e : V × Fin 3) (a : Fin N) :
    β * ∫ η, link p e a η * X η * torusWeight β p η ∂spinProduct N V ≤
      (1+β) * ∫ η, X η * torusWeight β p η ∂spinProduct N V := by
  classical
  let G (η : V → Spin N) := β * torusEnergy p η - β * link p e a η
  let J (b : (V × Fin 3) × Fin N) : ℝ := if b = (e,a) then 0 else β
  have hG (η : V → Spin N) : G η = ∑ b : (V × Fin 3) × Fin N,
      J b * ((η b.1.1).val b.2 * (η (b.1.1 + p (Pi.single b.1.2 1))).val b.2) := by
    have hs : β * torusEnergy p η = ∑ b : (V × Fin 3) × Fin N, β * link p b.1 b.2 η := by
      simp only [torusEnergy,← Finset.mul_sum,Fintype.sum_prod_type,link]
      congr! 3
      rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
      rfl
    have ho : β * link p e a η = ∑ b : (V × Fin 3) × Fin N,
        if b = (e,a) then β * link p b.1 b.2 η else 0 := by simp
    rw [show G η = β * torusEnergy p η - β * link p e a η from rfl,hs,ho,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    change _ = J b * link p b.1 b.2 η
    unfold J
    split <;> simp
  have hl : Tame (link (N := N) p e a) := (Tame.label _ _).mul (Tame.label _ _)
  have h1 (η : V → Spin N) : link p e a η ≤ 1 := (le_abs_self _).trans <| by
    rw [link,abs_mul]
    exact (mul_le_mul (label_abs_le _ _) (label_abs_le _ _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  let f (t : ℝ) := (1+β) * Real.cosh (β*t) - β*t * Real.sinh (β*t)
  let g (t : ℝ) := (1+β) * Real.sinh (β*t) - β*t * Real.cosh (β*t)
  have hf : Tame fun η => f (link (N := N) p e a η) := by
    refine hl.comp h1 (by unfold f; fun_prop) (.inl fun t => by simp [f]) fun t h0 ht => ?_
    have hv : 0 ≤ β*t := mul_nonneg hβ h0
    have hs := mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh (β*t)).le hv
    have hc := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hβ ht) (Real.cosh_pos (β*t)).le
    have := Real.cosh_pos (β*t)
    change 0 ≤ (1+β) * Real.cosh (β*t) - β*t * Real.sinh (β*t)
    linarith
  have hg : Tame fun η => g (link (N := N) p e a η) :=
    hl.comp h1 (by unfold g; fun_prop) (.inr fun t => by simp [g]; ring) fun t h0 ht =>
      sub_nonneg.mpr (mul_cosh_le hβ h0 ht)
  have hc : Continuous G := (continuous_const.mul (continuous_torusEnergy N p)).sub
    (continuous_const.mul hl.continuous)
  have hi {F : (V → Spin N) → ℝ} (hF : Continuous F) : Integrable F (spinProduct N V) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : Integrable (fun η => X η * f (link p e a η) * Real.exp (G η)) (spinProduct N V) :=
    hi ((hX.mul hf).continuous.mul hc.rexp)
  have hb : Integrable (fun η => X η * g (link p e a η) * Real.exp (G η)) (spinProduct N V) :=
    hi ((hX.mul hg).continuous.mul hc.rexp)
  have h := add_nonneg ((hX.mul hf).integral_exp_nonneg _ _ _ (fun b => by
      unfold J; split <;> [exact le_rfl; exact hβ]) hG)
    ((hX.mul hg).integral_exp_nonneg _ _ _ (fun b => by
      unfold J; split <;> [exact le_rfl; exact hβ]) hG)
  rw [← integral_add ha hb] at h
  have hw := continuous_torusWeight N β p
  have h2 : Integrable (fun η => X η * torusWeight β p η) (spinProduct N V) :=
    hi (hX.continuous.mul hw)
  have h3 : Integrable (fun η => link p e a η * X η * torusWeight β p η) (spinProduct N V) :=
    hi ((hl.continuous.mul hX.continuous).mul hw)
  rw [← sub_nonneg,← integral_const_mul,← integral_const_mul,
    ← integral_sub (h2.const_mul _) (h3.const_mul _)]
  refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_))
  have he : torusWeight β p η = (Real.cosh (β * link p e a η) + Real.sinh (β * link p e a η)) *
      Real.exp (G η) := by
    rw [Real.cosh_add_sinh,← Real.exp_add,torusWeight]
    congr 1
    simp only [G]
    ring
  simp only [he,f,g]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
