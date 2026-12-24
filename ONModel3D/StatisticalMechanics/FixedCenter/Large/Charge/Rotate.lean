module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Preserve
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Operator.Mul

/-! Exponential functions of a layer under turned transfers. At imaginary
parameters a turned transfer rotates the source, and by analytic
continuation the pairings only depend on the inner products of the source
with its turn, continuity/charge-sum.md, lines 22–35. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram Filter
open scoped ComplexConjugate InnerProductSpace Topology

variable {N : ℕ+} {B : Type*} [Fintype B]

/-- Two vectors with prescribed inner products can be reached by an isometry. -/
theorem exists_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c d : E} (h1 : ‖a‖ = ‖c‖) (h2 : ‖b‖ = ‖d‖)
    (h : ⟪a, b⟫_ℝ = ⟪c, d⟫_ℝ) : ∃ U : E ≃ₗᵢ[ℝ] E, U a = c ∧ U b = d := by
  let R := (ℝ ∙ (a - c))ᗮ.reflection
  have hR : R a = c := Submodule.reflection_sub h1
  let e := R b
  have he : ‖e‖ = ‖d‖ := (R.norm_map b).trans h2
  have hi : ⟪c, e⟫_ℝ = ⟪c, d⟫_ℝ := by
    rw [← hR, R.inner_map_map, h, hR]
  let S := (ℝ ∙ (e - d))ᗮ.reflection
  have hS : S e = d := Submodule.reflection_sub he
  have hc : S c = c := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hi, sub_self]
  exact ⟨R.trans S, by rw [LinearIsometryEquiv.trans_apply, hR, hc],
    by rw [LinearIsometryEquiv.trans_apply]; exact hS⟩

/-- The positive exponential with the same source at every site. -/
def wavefront (B : Type*) [Fintype B] (a : SpinSpace N) : C(B → Spin N, ℂ) :=
  ⟨fun s => ((Real.exp (∑ x, ⟪a, (s x).val⟫_ℝ) : ℝ) : ℂ), by fun_prop⟩

/-- The transfer operator of a layer with the same complex angle at all sites. -/
def motion (β : ℝ) (T : Turn N) (V : C(B → Spin N, ℝ)) (z : ℂ) :
    C(B → Spin N, ℂ) →L[ℂ] C(B → Spin N, ℂ) :=
  op (prior B N) (transfer V (expKernel (exponent β (fun _ : B => T) fun _ => z)))

theorem differentiable_kernel {β : ℝ} (hβ : 0 ≤ β) (T : Turn N) (V : C(B → Spin N, ℝ)) :
    Differentiable ℂ fun z : ℂ => transfer V (expKernel (exponent β (fun _ : B => T) fun _ => z)) := by
  have h1 : Differentiable ℂ fun z : ℂ => exponent β (fun _ : B => T) fun _ => z := by
    have h := (segment_family hβ (fun _ : B => T) 0 1).differentiable
    have he : (fun z : ℂ => exponent β (fun _ : B => T) fun _ => z) = fun z =>
        gram (wave β (fun _ : B => T) fun x => (((0 : B → ℝ) x : ℝ) : ℂ) +
          conj z * (((1 : B → ℝ) x : ℝ) : ℂ)) (wave β (fun _ : B => T) fun x =>
            (((0 : B → ℝ) x : ℝ) : ℂ) + z * (((1 : B → ℝ) x : ℝ) : ℂ)) := by
      funext z
      have hc : (fun x : B => (((0 : B → ℝ) x : ℝ) : ℂ) + conj z * (((1 : B → ℝ) x : ℝ) : ℂ)) =
          fun _ => conj z := by
        funext x
        simp
      have hd : (fun x : B => (((0 : B → ℝ) x : ℝ) : ℂ) + z * (((1 : B → ℝ) x : ℝ) : ℂ)) =
          fun _ => z := by
        funext x
        simp
      rw [hc, hd]
      exact (gram_wave_conj hβ (fun _ : B => T) fun _ => z).symm
    rw [he]
    exact h
  have h2 : Differentiable ℂ fun z : ℂ => expKernel (exponent β (fun _ : B => T) fun _ => z) := by
    simp only [expKernel_eq]
    exact fun z => (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (h1 z)
  let a : C((B → Spin N) × (B → Spin N), ℂ) := (halfWeight V).comp ⟨Prod.fst, continuous_fst⟩
  let b : C((B → Spin N) × (B → Spin N), ℂ) := (halfWeight V).comp ⟨Prod.snd, continuous_snd⟩
  exact (h2.const_mul a).mul_const b

theorem differentiable_motion {β : ℝ} (hβ : 0 ≤ β) (T : Turn N) (V : C(B → Spin N, ℝ)) {H : ℂ → C(B → Spin N, ℂ)}
    (hH : Differentiable ℂ H) : Differentiable ℂ fun z => motion β T V z (H z) := by
  let L := Pairing.lift (N := N) (B := B) ⟨Prod.snd, continuous_snd⟩
  have he : (fun z => motion β T V z (H z)) = fun z => Pairing.integrate
      (transfer V (expKernel (exponent β (fun _ : B => T) fun _ => z)) * L (H z)) := by
    funext z
    ext s
    rw [Pairing.integrate_apply]
    rfl
  rw [he]
  exact Pairing.integrate.differentiable.comp
    ((differentiable_kernel hβ T V).mul (L.differentiable.comp hH))

/-- The largest value of a constant angle is the bound of the motion. -/
theorem motion_real (β : ℝ) (T : Turn N) (V : C(B → Spin N, ℝ)) (t : ℝ) :
    motion β T V t = op (prior B N)
      (transfer V (expKernel (exponent β (fun _ : B => T) fun _ => (t : ℂ)))) := rfl

/-- Invariance of a potential under common rotations. -/
def Invariant (V : C(B → Spin N, ℝ)) : Prop :=
  ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, ∀ s, V (rotateLayer (fun _ => U) s) = V s

/-- A function of a layer after a common rotation. -/
def turned (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (f : C(B → Spin N, ℂ)) : C(B → Spin N, ℂ) :=
  f.comp ⟨rotateLayer fun _ => U, (rotateLayer fun _ => U).continuous⟩

theorem turned_wavefront (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (a : SpinSpace N) :
    turned U (wavefront B a) = wavefront B (U.symm a) := by
  ext s
  change ((Real.exp (∑ x, ⟪a, U (s x).val⟫_ℝ) : ℝ) : ℂ) = ((Real.exp (∑ x, ⟪U.symm a, (s x).val⟫_ℝ) : ℝ) : ℂ)
  congr 3
  funext x
  rw [← U.inner_map_map (U.symm a), U.apply_symm_apply]

theorem integral_turned (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (f : (B → Spin N) → ℂ) :
    (∫ s, f (rotateLayer (fun _ => U) s) ∂prior B N) = ∫ s, f s ∂prior B N :=
  (rotateLayer_preserving fun _ => U).integral_comp (rotateLayer fun _ => U).measurableEmbedding f

variable {β : ℝ} {V : C(B → Spin N, ℝ)}

/-- At an imaginary parameter the motion rotates its argument. -/
theorem motion_mul_I (hV : Invariant V) (T : Turn N) (y : ℝ) (f : C(B → Spin N, ℂ)) :
    motion β T V (y * Complex.I) f = motion β T V 0 (turned (T.rotation (-y)) f) := by
  ext s
  change (∫ u, (Real.exp (V s / 2) : ℂ) * Complex.exp (β * ∑ x, T.link (y * Complex.I) (s x).val
      (u x).val) * (Real.exp (V u / 2) : ℂ) * f u ∂prior B N) =
    ∫ u, (Real.exp (V s / 2) : ℂ) * Complex.exp (β * ∑ x, T.link 0 (s x).val (u x).val) *
      (Real.exp (V u / 2) : ℂ) * f (rotateLayer (fun _ => T.rotation (-y)) u) ∂prior B N
  rw [← integral_turned (T.rotation (-y)) fun u => (Real.exp (V s / 2) : ℂ) * Complex.exp (β * ∑ x,
    T.link (y * Complex.I) (s x).val (u x).val) * (Real.exp (V u / 2) : ℂ) * f u]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [hV]
  congr 4
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [T.link_mul_I, T.link_zero, rotateLayer_apply, Turn.rotation_apply, T.rotate_add,
    add_neg_cancel, T.rotate_zero]

theorem motion_zero_turned (hV : Invariant V) (T : Turn N) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (f : C(B → Spin N, ℂ)) :
    motion β T V 0 (turned U f) = turned U (motion β T V 0 f) := by
  ext s
  change (∫ u, (Real.exp (V s / 2) : ℂ) * Complex.exp (β * ∑ x, T.link 0 (s x).val (u x).val) *
      (Real.exp (V u / 2) : ℂ) * f (rotateLayer (fun _ => U) u) ∂prior B N) =
    ∫ u, (Real.exp (V (rotateLayer (fun _ => U) s) / 2) : ℂ) * Complex.exp (β * ∑ x,
      T.link 0 (rotateLayer (fun _ => U) s x).val (u x).val) * (Real.exp (V u / 2) : ℂ) * f u
        ∂prior B N
  rw [← integral_turned U fun u => (Real.exp (V (rotateLayer (fun _ => U) s) / 2) : ℂ) *
    Complex.exp (β * ∑ x, T.link 0 (rotateLayer (fun _ => U) s x).val (u x).val) *
      (Real.exp (V u / 2) : ℂ) * f u]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [hV, hV]
  congr 4
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [T.link_zero, T.link_zero, rotateLayer_apply, rotateLayer_apply, U.inner_map_map]

theorem motion_zero_pow_turned (hV : Invariant V) (T : Turn N)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (n : ℕ) (f : C(B → Spin N, ℂ)) :
    ((motion β T V 0)^n) (turned U f) = turned U (((motion β T V 0)^n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, motion_zero_turned hV, ← mul_apply_eq_comp, ← pow_succ']

theorem motion_pow_wavefront (hV : Invariant V) (T : Turn N) (y : ℝ) (n : ℕ) (a : SpinSpace N) :
    ((motion β T V (y * Complex.I))^n) (wavefront B a) =
      ((motion β T V 0)^n) (wavefront B (T.rotate (n * y) a)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, T.rotate_zero]
    rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, motion_mul_I hV, ← motion_zero_pow_turned hV,
      turned_wavefront, ← mul_apply_eq_comp, ← pow_succ', Turn.rotation_symm_apply, T.rotate_add,
      neg_neg]
    congr 3
    push_cast
    ring

theorem dot_turned (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (f g : C(B → Spin N, ℂ)) :
    dot (prior B N) (turned U f) (turned U g) = dot (prior B N) f g :=
  integral_turned U fun s => conj (f s) * g s

theorem motion_zero_congr (S T : Turn N) : motion β S V 0 = motion β T V 0 := by
  unfold motion
  congr 3
  ext p
  change β * ∑ x, S.link 0 (p.1 x).val (p.2 x).val = β * ∑ x, T.link 0 (p.1 x).val (p.2 x).val
  simp only [Turn.link_zero]

/-- Pairings of exponentials agree for two turns whose sources have the same
norm and the same turned norm. -/
theorem dot_motion_eq (hβ : 0 ≤ β) (hV : Invariant V) (S T : Turn N) {a b : SpinSpace N}
    (h1 : ‖a‖ = ‖b‖) (h2 : ‖S.op a‖ = ‖T.op b‖) (n : ℕ) (z : ℂ) :
    dot (prior B N) (wavefront B a) (((motion β S V z)^n) (wavefront B a)) =
      dot (prior B N) (wavefront B b) (((motion β T V z)^n) (wavefront B b)) := by
  let F (T : Turn N) (a : SpinSpace N) (z : ℂ) :=
    dot (prior B N) (wavefront B a) (((motion β T V z)^n) (wavefront B a))
  have hd (T : Turn N) (a : SpinSpace N) : Differentiable ℂ (F T a) := by
    have h : Differentiable ℂ fun z => ((motion β T V z)^n) (wavefront B a) := by
      induction n with
      | zero => exact differentiable_const _
      | succ n ih =>
        have hs : (fun z => ((motion β T V z)^(n+1)) (wavefront B a)) =
            fun z => motion β T V z (((motion β T V z)^n) (wavefront B a)) := by
          funext z
          rw [pow_succ', mul_apply_eq_comp]
        rw [hs]
        exact differentiable_motion hβ T V ih
    exact (dotRight (prior B N) (wavefront B a)).differentiable.comp h
  have hi (y : ℝ) : F S a (y * Complex.I) = F T b (y * Complex.I) := by
    change dot _ _ _ = dot _ _ _
    rw [motion_pow_wavefront hV, motion_pow_wavefront hV]
    have ha (U : Turn N) (c : SpinSpace N) (t : ℝ) : ‖U.rotate t c‖ = ‖c‖ :=
      (U.rotation t).norm_map c
    have hc (U : Turn N) (c : SpinSpace N) (t : ℝ) :
        ⟪c, U.rotate t c⟫_ℝ = ‖c‖^2 - (1 - Real.cos t) * ‖U.op c‖^2 := by
      rw [U.inner_rotate_right, U.inner_op_self, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, mul_zero, add_zero]
    obtain ⟨U, hU1, hU2⟩ := exists_isometry (a := a) (b := S.rotate (n * y) a) (c := b)
      (d := T.rotate (n * y) b) h1 (by rw [ha, ha, h1]) (by rw [hc, hc, h1, h2])
    rw [← dot_turned U.symm (wavefront B a), ← motion_zero_pow_turned hV, turned_wavefront,
      turned_wavefront, LinearIsometryEquiv.symm_symm, hU1, hU2, motion_zero_congr S T]
  have he : F S a = F T b := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0)
      ((hd S a).differentiableOn.analyticOnNhd isOpen_univ)
      ((hd T b).differentiableOn.analyticOnNhd isOpen_univ) ?_
    have ht : Tendsto (fun k : ℕ => ((1 / ((k:ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h0 := (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h3 := h0.mul_const Complex.I
        rwa [Complex.ofReal_zero, zero_mul] at h3
      · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
    exact ht.frequently (Frequently.of_forall fun k => hi _)
  exact congrFun he z

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
