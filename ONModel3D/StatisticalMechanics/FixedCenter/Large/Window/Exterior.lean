module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Potential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditioning a torus law on the spins outside an independent set of sites,
uniform-phase-diagram/center/smooth.md, lines 53–70. Given the exterior the
spins of the set are independent, with a linear energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T] [DecidableEq T] {S : Finset T}

/-- The configuration with the spins of `S` replaced. -/
def fill (S : Finset T) (ξ : S → Spin N) (η : T → Spin N) (t : T) : Spin N :=
  if h : t ∈ S then ξ ⟨t,h⟩ else η t

omit [Fintype T] in
theorem fill_mem (ξ : S → Spin N) (η : T → Spin N) (s : S) : fill S ξ η s = ξ s := by
  simp [fill]

omit [Fintype T] in
theorem fill_notMem (ξ : S → Spin N) (η : T → Spin N) {t : T} (h : t ∉ S) :
    fill S ξ η t = η t := by
  simp [fill, h]

omit [Fintype T] in
theorem continuous_fill (S : Finset T) :
    Continuous fun x : (S → Spin N) × (T → Spin N) => fill S x.1 x.2 := by
  refine continuous_pi fun t => ?_
  by_cases h : t ∈ S
  · simp only [fill, h, dite_true]
    exact (continuous_apply _).comp continuous_fst
  · simp only [fill, h, dite_false]
    exact (continuous_apply _).comp continuous_snd

instance prior_sFinite {I : Type*} [Fintype I] : SFinite (prior I N) :=
  @instSFiniteOfSigmaFinite _ _ _ inferInstance

/-- Resampling the spins of a set preserves the product law. -/
theorem fill_measurePreserving (S : Finset T) :
    MeasurePreserving (fun x : (S → Spin N) × (T → Spin N) => fill S x.1 x.2)
      ((prior S N).prod (prior T N)) (prior T N) := by
  refine ⟨(continuous_fill S).measurable, ?_⟩
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [Measure.map_apply (continuous_fill S).measurable (.univ_pi hA)]
  have he : (fun x : (S → Spin N) × (T → Spin N) => fill S x.1 x.2) ⁻¹' Set.univ.pi A =
      (Set.univ.pi fun s : S => A s) ×ˢ
        (Set.univ.pi fun t => if t ∈ S then Set.univ else A t) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun s => ?_, fun t => ?_⟩
      · simpa only [fill_mem] using h s
      · by_cases ht : t ∈ S
        · simp [ht]
        · simpa only [ht, ite_false, fill_notMem x.1 x.2 ht] using h t
    · intro h t
      by_cases ht : t ∈ S
      · simpa only [fill_mem] using (fill_mem x.1 x.2 ⟨t,ht⟩).symm ▸ h.1 ⟨t,ht⟩
      · have h2 := h.2 t
        rw [ite_eq_right ht] at h2
        rwa [fill_notMem x.1 x.2 ht]
  rw [he, Measure.prod_prod]
  simp only [prior, Measure.pi_pi]
  have h1 : ∏ s : S, sphereLaw N (A s) = ∏ t, if t ∈ S then sphereLaw N (A t) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    exact Finset.prod_coe_sort S fun t => sphereLaw N (A t)
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t ∈ S <;> simp [ht]

theorem integral_fill (S : Finset T) {F : (T → Spin N) → ℝ} (hF : Continuous F) :
    ∫ η, F η ∂prior T N = ∫ η, ∫ ξ, F (fill S ξ η) ∂prior S N ∂prior T N := by
  have hc : Continuous fun x : (S → Spin N) × (T → Spin N) => F (fill S x.1 x.2) :=
    hF.comp (continuous_fill S)
  have hi : Integrable (fun x : (S → Spin N) × (T → Spin N) => F (fill S x.1 x.2))
      ((prior S N).prod (prior T N)) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := (fill_measurePreserving (N := N) S).map_eq
  have h1 : ∫ η, F η ∂prior T N = ∫ x : (S → Spin N) × (T → Spin N), F (fill S x.1 x.2)
      ∂(prior S N).prod (prior T N) := by
    conv_lhs => rw [← h]
    exact integral_map (continuous_fill S).measurable.aemeasurable hF.aestronglyMeasurable
  rw [h1, integral_prod_symm _ hi]

variable [AddCommGroup T]

/-- The field of the neighbors of a site. -/
def field (β : ℝ) (p : Site →+ T) (η : T → Spin N) (t : T) (c : Fin N) : ℝ :=
  β * ∑ l : Fin 3, ((η (t + p (Pi.single l 1))).val c + (η (t - p (Pi.single l 1))).val c)

/-- No edge joins two sites of the set. -/
def Independent (p : Site →+ T) (S : Finset T) : Prop :=
  ∀ t ∈ S, ∀ l : Fin 3, t + p (Pi.single l 1) ∉ S

/-- The energy which does not read the spins of the set. -/
def remainder (β : ℝ) (p : Site →+ T) (S : Finset T) (η : T → Spin N) : ℝ :=
  action β p η - ∑ s : S, ∑ c, field β p η s c * (η s).val c

omit [Fintype T] [DecidableEq T] in
theorem field_sq_le {β : ℝ} (p : Site →+ T) (η : T → Spin N) (t : T) :
    ∑ c, field β p η t c ^ 2 ≤ (6 * β)^2 := by
  let v : SpinSpace N := ∑ l : Fin 3,
    ((η (t + p (Pi.single l 1))).val + (η (t - p (Pi.single l 1))).val)
  have hv : ‖v‖ ≤ 6 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (norm_add_le _ _).trans
      (add_le_add (norm_eq_of_mem_sphere _).le (norm_eq_of_mem_sphere _).le)).trans_eq ?_)
    norm_num
  have he (c : Fin N) : field β p η t c = β * v c := by
    simp only [field, v, WithLp.ofLp_sum, WithLp.ofLp_add, Finset.sum_apply, Pi.add_apply]
  have hn : ∑ c, v c ^ 2 = ‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  simp only [he, mul_pow, ← Finset.mul_sum, hn]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg β)

/-- The action splits into the linear energy of the set and the remainder. -/
theorem action_fill {β : ℝ} {p : Site →+ T} (hS : Independent p S) (ξ : S → Spin N)
    (η : T → Spin N) :
    action β p (fill S ξ η) =
      potential (fun s : S => field β p η s) ξ + remainder β p S η := by
  let ζ := fill S ξ η
  let h (t : T) : SpinSpace N := ∑ l : Fin 3,
    ((η (t + p (Pi.single l 1))).val + (η (t - p (Pi.single l 1))).val)
  have hedge (t : T) (l : Fin 3) :
      ⟪(ζ t).val,(ζ (t + p (Pi.single l 1))).val⟫_ℝ =
        ⟪(η t).val,(η (t + p (Pi.single l 1))).val⟫_ℝ +
          ⟪(ζ t).val - (η t).val,(η (t + p (Pi.single l 1))).val⟫_ℝ +
            ⟪(ζ (t + p (Pi.single l 1))).val - (η (t + p (Pi.single l 1))).val,(η t).val⟫_ℝ := by
    have h0 : ⟪(ζ t).val - (η t).val,
        (ζ (t + p (Pi.single l 1))).val - (η (t + p (Pi.single l 1))).val⟫_ℝ = 0 := by
      by_cases ht : t ∈ S
      · rw [show ζ (t + p (Pi.single l 1)) = η (t + p (Pi.single l 1)) from
          fill_notMem ξ η (hS t ht l), sub_self, inner_zero_right]
      · rw [show ζ t = η t from fill_notMem ξ η ht, sub_self, inner_zero_left]
    rw [real_inner_comm (η t).val]
    simp only [inner_sub_left, inner_sub_right] at h0 ⊢
    linarith only [h0]
  have hsum : torusEnergy p ζ = torusEnergy p η + ∑ t, ⟪(ζ t).val - (η t).val,h t⟫_ℝ := by
    unfold torusEnergy
    simp only [hedge, Finset.sum_add_distrib, h, inner_sum, inner_add_right]
    rw [add_assoc]
    congr 2
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := T))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (p (Pi.single l 1)))
      (fun t => ⟪(ζ t).val - (η t).val,(η (t - p (Pi.single l 1))).val⟫_ℝ)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hin (t : T) (v : SpinSpace N) :
      ⟪v,h t⟫_ℝ * β = ∑ c, field β p η t c * v c := by
    have he (c : Fin N) : field β p η t c = β * h t c := by
      simp only [field, h, WithLp.ofLp_sum, WithLp.ofLp_add, Finset.sum_apply, Pi.add_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [he]
    simp only [star_trivial]
    ring
  have hs : ∑ t, ⟪(ζ t).val - (η t).val,h t⟫_ℝ =
      ∑ s : S, ⟪(ξ s).val - (η s).val,h s⟫_ℝ := by
    refine (Fintype.sum_of_injective (Subtype.val : S → T) Subtype.val_injective _ _
      (fun t ht => ?_) fun s => ?_).symm
    · have : t ∉ S := fun hm => ht ⟨⟨t,hm⟩,rfl⟩
      rw [show ζ t = η t from fill_notMem ξ η this, sub_self, inner_zero_left]
    · rw [show ζ s = ξ s from fill_mem ξ η s]
  have hf : β * ∑ s : S, ⟪(ξ s).val - (η s).val,h s⟫_ℝ =
      potential (fun s : S => field β p η s) ξ -
        ∑ s : S, ∑ c, field β p η s c * (η s).val c := by
    rw [potential, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm, hin, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by
      rw [WithLp.ofLp_sub, Pi.sub_apply, mul_sub]
  unfold action remainder action
  change β * torusEnergy p ζ = _
  rw [hsum, hs, mul_add, hf]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
