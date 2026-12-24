module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Approximation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! The visible coordinates of all sites as one Euclidean space, and polynomials
which approximate a smooth function of the visible coordinates together with
its gradient, uniform-phase-diagram/center/sign.md, lines 20–33 and 95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MvPolynomial LeeYang PhaseDiagram Metric
open Projection (Poly ev visible continuous_ev visible_X)

variable {I : Type} {N : ℕ+} {a : Fin N}

theorem continuous_view : Continuous (view a) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k.val).continuous.comp continuous_subtypeVal)

theorem continuous_views : Continuous (views (I := I) a) :=
  continuous_pi fun i => continuous_view.comp (continuous_apply i)

theorem norm_view_sq (s : Spin N) : ‖view a s‖ ^ 2 = 1 - s.val a ^ 2 := by
  have h7 : ∑ k, s.val k ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq s.val
    rw [norm_eq_of_mem_sphere, one_pow] at this
    exact this.symm
  rw [sum_outside (a := a), sum_visible] at h7
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ k : {k : Fin N // k ≠ a}, s.val k.val ^ 2 = _
  linarith only [h7]

theorem norm_view_le (s : Spin N) : ‖view a s‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).mp (by
    rw [norm_view_sq]
    linarith only [sq_nonneg (s.val a)])

variable [Fintype I]

/-- The index of the visible coordinates of all sites. -/
abbrev Index (I : Type) (a : Fin N) := I × {k : Fin N // k ≠ a}

/-- Split the visible coordinates into sites. -/
def unflatten (I : Type) [Fintype I] (a : Fin N) :
    EuclideanSpace ℝ (Index I a) →L[ℝ] (I → View a) :=
  ContinuousLinearMap.pi fun i => (EuclideanSpace.equiv {k : Fin N // k ≠ a} ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (i, k))

omit [Fintype I] in
@[simp] theorem unflatten_apply [Fintype I] (x : EuclideanSpace ℝ (Index I a)) (i : I)
    (k : {k : Fin N // k ≠ a}) : unflatten I a x i k = x (i, k) := rfl

/-- The visible coordinates of a configuration in one Euclidean space. -/
def flatten (a : Fin N) (σ : I → Spin N) : EuclideanSpace ℝ (Index I a) :=
  WithLp.toLp 2 fun p => (σ p.1).val p.2.val

theorem unflatten_flatten (σ : I → Spin N) : unflatten I a (flatten a σ) = views a σ := rfl

/-- The visible coordinates of all sites in the closed balls. -/
def region (I : Type) [Fintype I] (a : Fin N) : Set (EuclideanSpace ℝ (Index I a)) :=
  {x | ∀ i, ‖unflatten I a x i‖ ≤ 1}

theorem norm_unflatten (x : EuclideanSpace ℝ (Index I a)) :
    ‖x‖ ^ 2 = ∑ i, ‖unflatten I a x i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl

theorem isCompact_region : IsCompact (region I a) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h : region I a = ⋂ i, {x | ‖unflatten I a x i‖ ≤ 1} := by
      ext x
      simp [region]
    rw [h]
    exact isClosed_iInter fun i => isClosed_le
      ((continuous_apply i).comp (unflatten I a).continuous).norm continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨Fintype.card I + 1, fun x hx => ?_⟩
    have h1 : ‖x‖ ^ 2 ≤ Fintype.card I := by
      rw [norm_unflatten]
      refine (Finset.sum_le_card_nsmul _ _ (1:ℝ) fun i _ => ?_).trans_eq (by simp)
      exact pow_le_one₀ (norm_nonneg _) (hx i)
    nlinarith only [h1, sq_nonneg (‖x‖ - 1), norm_nonneg x, Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

theorem flatten_mem (σ : I → Spin N) : flatten a σ ∈ region I a := fun i => norm_view_le (σ i)

variable [DecidableEq I]

theorem unflatten_single (i : I) (k : {k : Fin N // k ≠ a}) :
    unflatten I a (EuclideanSpace.single (i, k) 1) =
      Pi.single i (EuclideanSpace.single k (1:ℝ)) := by
  funext j
  ext l
  rw [unflatten_apply]
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

omit [Fintype I] [DecidableEq I] in
/-- The norm of a functional in coordinates. -/
theorem norm_functional_sq (L : View a →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ k, L (EuclideanSpace.single k 1) ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ (View a)).symm L
  have h1 : ‖L‖ = ‖v‖ := ((InnerProductSpace.toDual ℝ (View a)).symm.norm_map L).symm
  rw [h1, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : inner ℝ v (EuclideanSpace.single k (1:ℝ)) = L (EuclideanSpace.single k 1) :=
    InnerProductSpace.toDual_symm_apply
  rw [← h2, EuclideanSpace.inner_single_right]
  simp

/-- Approximation of a smooth visible function by visible polynomials. -/
theorem exists_visible {F : (I → View a) → ℝ} (hF : IsSmooth F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q ∈ visible I a a, ∀ σ : I → Spin N, |ev Q σ - F (views a σ)| ≤ δ ∧
      ∀ i, ∀ k : {k : Fin N // k ≠ a}, |ev (pderiv (i, k.val) Q) σ -
        slope F i (views a σ) (EuclideanSpace.single k 1)| ≤ δ := by
  obtain ⟨O, hO, hB, hf⟩ := hF
  have hO' : IsOpen (unflatten I a ⁻¹' O) := hO.preimage (unflatten I a).continuous
  have hR : region I a ⊆ unflatten I a ⁻¹' O := fun x hx => hB hx
  have hf' : ContDiffOn ℝ 1 (fun x => F (unflatten I a x)) (unflatten I a ⁻¹' O) :=
    hf.comp (unflatten I a).contDiff.contDiffOn fun x hx => hx
  obtain ⟨P, hP⟩ := approx_one hO' isCompact_region hR hf' hδ
  let j : Index I a → I × Fin N := fun p => (p.1, p.2.val)
  have hj : Function.Injective j := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Subtype.ext h2)
  have he (q : MvPolynomial (Index I a) ℝ) (σ : I → Spin N) :
      ev (rename j q) σ = value q (flatten a σ) := by
    rw [ev, eval_rename]
    rfl
  have hv (q : MvPolynomial (Index I a) ℝ) : rename j q ∈ visible I a a := by
    induction q using MvPolynomial.induction_on with
    | C c => simpa using (visible I a a).algebraMap_mem c
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p k hp => simpa using mul_mem hp (visible_X k.2.2 k.2.2 k.1)
  refine ⟨rename j P, hv P, fun σ => ⟨?_, fun i k => ?_⟩⟩
  · rw [he]
    exact (hP _ (flatten_mem σ)).1
  · have h1 : pderiv (i, k.val) (rename j P) = rename j (pderiv (i, k) P) :=
      pderiv_rename (R := ℝ) hj (i, k) P
    have h2 : fderiv ℝ (fun x => F (unflatten I a x)) (flatten a σ)
        (EuclideanSpace.single (i, k) 1) = slope F i (views a σ) (EuclideanSpace.single k 1) := by
      have h3 : DifferentiableAt ℝ F (unflatten I a (flatten a σ)) :=
        (hf.differentiableOn one_ne_zero).differentiableAt
          (hO.mem_nhds (hB (flatten_mem (a := a) σ)))
      have h4 := h3.hasFDerivAt.comp (flatten a σ) (unflatten I a).hasFDerivAt
      have h5 : fderiv ℝ (fun x => F (unflatten I a x)) (flatten a σ) =
          (fderiv ℝ F (unflatten I a (flatten a σ))).comp (unflatten I a) := h4.fderiv
      rw [h5, ContinuousLinearMap.comp_apply, unflatten_single]
      rfl
    rw [h1, he, ← h2]
    exact (hP _ (flatten_mem σ)).2 (i, k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
