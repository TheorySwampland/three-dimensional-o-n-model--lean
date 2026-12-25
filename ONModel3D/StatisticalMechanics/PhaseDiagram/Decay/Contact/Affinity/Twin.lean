module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Gap
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Mean

/-! Two fields on the same slots as one vector state on two copies of the slots, with the
same edge weights and with means that differ by a multiple of the common direction. The
masses of both fields and their derivatives are linear in the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Finset FixedCenter.Large.Wick Stiffness.Predict
open scoped ComplexConjugate


theorem matching_embed {ι ι' K : Type*} [DecidableEq ι] [DecidableEq ι'] [CommRing K] (f : ι ↪ ι')
    {b : ι' → K} {Q : ι' → ι' → K} (hQ : ∀ s t, Q s t = Q t s) (S : Finset ι) :
    matching b Q (S.map f) = matching (fun a => b (f a)) (fun a a' => Q (f a) (f a')) S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · simp only [map_empty, matching_empty]
    · have hc := card_erase_lt_of_mem hs
      have he (T : Finset ι) (a : ι) : (T.map f).erase (f a) = (T.erase a).map f :=
        (map_erase f T a).symm
      rw [matching_eq hQ (mem_map_of_mem f hs), matching_eq (fun a a' => hQ _ _) hs, he, ih _ hc _ rfl,
        sum_map]
      congr 1
      exact sum_congr rfl fun t _ => by rw [he, ih _ ((card_erase_le).trans_lt hc) _ rfl]

variable {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

theorem avg_inl {X : Type} [Fintype X] [Nonempty X] (g : (τ → X) → ℝ) :
    avg (fun σ : τ ⊕ τ → X => g fun a => σ (.inl a)) = avg g := by
  have h : (∑ σ : τ ⊕ τ → X, g fun a => σ (.inl a)) = Fintype.card (τ → X) * ∑ α, g α := by
    rw [← (Equiv.sumArrowEquivProdArrow τ τ X).symm.sum_comp, Fintype.sum_prod_type]
    simp [Equiv.sumArrowEquivProdArrow, mul_sum]
  have hc : (Fintype.card (τ ⊕ τ → X) : ℝ) = Fintype.card (τ → X) * Fintype.card (τ → X) := by
    rw [Fintype.card_congr (Equiv.sumArrowEquivProdArrow τ τ X), Fintype.card_prod, Nat.cast_mul]
  have h0 : (Fintype.card (τ → X) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg, h, hc, avg, mul_div_mul_left _ _ h0]

theorem avg_inr {X : Type} [Fintype X] [Nonempty X] (g : (τ → X) → ℝ) :
    avg (fun σ : τ ⊕ τ → X => g fun a => σ (.inr a)) = avg g := by
  rw [← avg_inl g]
  simp only [avg]
  congr 1
  rw [← ((Equiv.sumComm τ τ).arrowCongr (Equiv.refl X)).sum_comp]
  exact sum_congr rfl fun σ _ => by simp [Equiv.arrowCongr]

/-- The real functionals of a family of states. -/
abbrev Family (τ κ : Type) := ((τ ⊕ τ → κ → ℤˣ) → Finset ((τ ⊕ τ) ⊕ (τ ⊕ τ)) → ℂ)

/-- The real part of one entry. -/
def entry (σ : τ ⊕ τ → κ → ℤˣ) (X : Finset ((τ ⊕ τ) ⊕ (τ ⊕ τ))) : Family τ κ →ₗ[ℝ] ℝ where
  toFun p := (p σ X).re
  map_add' _ _ := rfl
  map_smul' c p := by simp

/-- The mean square of the reading of the slots `T` in one copy. -/
def mass (f : τ ↪ τ ⊕ τ) (T : Finset τ) : Family τ κ →ₗ[ℝ] ℝ :=
  (Fintype.card (τ ⊕ τ → κ → ℤˣ) : ℝ)⁻¹ • ∑ σ, entry σ ((T.map f).disjSum (T.map f))

/-- The reading of all slots of one copy against its derivative. -/
def lead (f : τ ↪ τ ⊕ τ) (u : τ → ℝ) (e : κ → ℝ) : Family τ κ →ₗ[ℝ] ℝ :=
  (Fintype.card (τ ⊕ τ → κ → ℤˣ) : ℝ)⁻¹ • ∑ σ, ∑ k, (u k * dot e (sign (σ (f k)))) •
    entry σ ((univ.map f).disjSum ((univ.erase k).map f))

theorem mass_apply (f : τ ↪ τ ⊕ τ) (T : Finset τ) (p : Family τ κ) :
    mass f T p = avg fun σ => (p σ ((T.map f).disjSum (T.map f))).re := by
  simp [mass, entry, avg, div_eq_inv_mul]

theorem lead_apply (f : τ ↪ τ ⊕ τ) (u : τ → ℝ) (e : κ → ℝ) (p : Family τ κ) :
    lead f u e p = avg fun σ => ∑ k, u k * dot e (sign (σ (f k))) *
      (p σ ((univ.map f).disjSum ((univ.erase k).map f))).re := by
  simp [lead, entry, avg, div_eq_inv_mul]

/-- The path sum as a linear functional. -/
def pathsLinear (C : τ → τ → ℝ) (u : τ → ℝ) : (Finset τ → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := paths C u φ univ
  map_add' φ ψ := by simpa using! paths_add (C := C) (u := u) (φ := φ) (ψ := ψ) univ 1 1
  map_smul' c φ := by simpa using! paths_add (C := C) (u := u) (φ := φ) (ψ := 0) univ c 0

/-- The deviation of the two masses from the prescribed ratio. -/
def defect₂ (c : ℝ) : Family τ κ →ₗ[ℝ] ℝ :=
  c • mass Function.Embedding.inl univ - c⁻¹ • mass Function.Embedding.inr univ

/-- The excess of the comparison, with the geometric means replaced by weighted sums. -/
def excess₂ (C : τ → τ → ℝ) (u : τ → ℝ) (e : κ → ℝ) (r : Finset τ → ℝ) (c t : ℝ) :
    Family τ κ →ₗ[ℝ] ℝ :=
  c • lead Function.Embedding.inl u e - c⁻¹ • lead Function.Embedding.inr u e -
    t • (pathsLinear C u ∘ₗ LinearMap.pi fun T =>
      (r T / 2) • mass Function.Embedding.inl T + ((r T)⁻¹ / 2) • mass Function.Embedding.inr T)

/-- Linear functionals of finitely many entries are bounded. -/
theorem exists_linear_bound (Λ : Family τ κ →ₗ[ℝ] ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ p B,
    (∀ σ T, ‖p σ T‖ ≤ B) → |Λ p| ≤ c * B := by
  refine ⟨‖Λ.toContinuousLinearMap‖, norm_nonneg _, fun p B h => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (h (fun _ _ => 1) ∅)
  refine (Λ.toContinuousLinearMap.le_opNorm p).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hB).mpr fun σ => (pi_norm_le_iff_of_nonneg hB).mpr (h σ)

/-- The two copies have the same edge weights, and their means differ by `t * u a * e`. -/
def IsTwin (u : τ → ℝ) (e : κ → ℝ) (t : ℝ) (β : τ ⊕ τ → κ → ℂ)
    (D : τ ⊕ τ → τ ⊕ τ → κ → κ → ℂ) : Prop :=
  (∀ a k, β (.inl a) k - β (.inr a) k = ((t * u a * e k : ℝ) : ℂ)) ∧
    ∀ a b k l, D (.inl a) (.inl b) k l = D (.inr a) (.inr b) k l

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] in
theorem IsTwin.step {u : τ → ℝ} {e : κ → ℝ} {t : ℝ} {β : τ ⊕ τ → κ → ℂ}
    {D : τ ⊕ τ → τ ⊕ τ → κ → κ → ℂ} (h : IsTwin u e t β D) {y : τ ⊕ τ → ℝ}
    (hy : ∀ a, y (.inl a) = y (.inr a)) (f : κ → ℝ) (g : ℝ) (s : ℂ) :
    IsTwin u e t (fun a k => β a k + g * (s * ((y a * f k : ℝ) : ℂ))) fun a b k l => D a b k l +
      (1 - s ^ 2) * (((y a * f k : ℝ) : ℂ) * ((y b * f l : ℝ) : ℂ)) :=
  ⟨fun a k => by simp only [hy, add_sub_add_right_eq_sub, h.1], fun a b k l => by
    simp only [h.2, hy]⟩

variable {β : τ ⊕ τ → κ → ℂ} {D : τ ⊕ τ → τ ⊕ τ → κ → κ → ℂ}

omit [DecidableEq κ] in
theorem polynomial_embed (hD : ∀ a b k l, D a b k l = D b a l k) (u₀ : τ ⊕ τ → κ → ℝ)
    (f : τ ↪ τ ⊕ τ) (σ : τ ⊕ τ → κ → ℤˣ) (S : Finset τ) :
    polynomial β D (S.map f) (fill univ σ (lifted u₀)) =
      value (fun a => β (f a)) (fun a b => D (f a) (f b)) S fun a => σ (f a) := by
  rw [polynomial, matching_embed f (lift_comm hD _)]
  simp only [value, polynomial]
  congr 1
  · funext a
    simp [pull, fill]
  · funext a b
    simp [lift, fill]

omit [DecidableEq κ] in
theorem state_embed (hD : ∀ a b k l, D a b k l = D b a l k) (u₀ : τ ⊕ τ → κ → ℝ) (f : τ ↪ τ ⊕ τ)
    (σ : τ ⊕ τ → κ → ℤˣ) (T T' : Finset τ) :
    state (reading univ u₀) β D (fun _ _ _ => 0) σ ((T.map f).disjSum (T'.map f)) =
      conj (value (fun a => β (f a)) (fun a b => D (f a) (f b)) T fun a => σ (f a)) *
        value (fun a => β (f a)) (fun a b => D (f a) (f b)) T' fun a => σ (f a) := by
  rw [state_pure hD, polynomial_embed hD, polynomial_embed hD]

theorem mass_state (hD : ∀ a b k l, D a b k l = D b a l k) (u₀ : τ ⊕ τ → κ → ℝ) (f : τ ↪ τ ⊕ τ)
    (hf : ∀ g : (τ → κ → ℤˣ) → ℝ, avg (fun σ : τ ⊕ τ → κ → ℤˣ => g fun a => σ (f a)) = avg g)
    (T : Finset τ) : mass f T (state (reading univ u₀) β D fun _ _ _ => 0) =
      energy (fun a => β (f a)) (fun a b => D (f a) (f b)) T := by
  rw [mass_apply, energy, ← hf]
  refine congrArg avg (funext fun σ => ?_)
  rw [state_embed hD, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem lead_state (hD : ∀ a b k l, D a b k l = D b a l k) (u₀ : τ ⊕ τ → κ → ℝ) (f : τ ↪ τ ⊕ τ)
    (hf : ∀ g : (τ → κ → ℤˣ) → ℝ, avg (fun σ : τ ⊕ τ → κ → ℤˣ => g fun a => σ (f a)) = avg g)
    (u : τ → ℝ) (e : κ → ℝ) : lead f u e (state (reading univ u₀) β D fun _ _ _ => 0) =
      work (fun a => β (f a)) (fun a b => D (f a) (f b)) u e := by
  rw [lead_apply, work, ← hf]
  refine congrArg avg (funext fun σ => ?_)
  rw [change, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [state_embed hD, ← Complex.re_ofReal_mul]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
