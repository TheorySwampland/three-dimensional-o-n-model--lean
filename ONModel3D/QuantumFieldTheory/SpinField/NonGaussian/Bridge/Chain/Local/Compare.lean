module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Lower

/-! Integrate the triangle against leg windows. The arm of one window is at most a multiple of the arm of another one, and it is at least a multiple of the magnetic profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Pair (profile)
open Harmonic.Limit (value)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ} {x y : Point 2}

theorem leg_ne (ha : Leg t a) {q : Point 2} (hq : a q ≠ 0) (hx : ‖x‖ < t) : q ≠ x := fun h => by
  have := ha.clear q hq
  rw [h] at this
  linarith only [this,hx]

theorem ae_off_diagonal : ∀ᵐ p : Point 2 × Point 2 ∂volume.prod volume, p.1 ≠ p.2 := by
  have h := Measure.ae_prod_iff_ae_ae (μ := (volume : Measure (Point 2))) (ν := (volume : Measure (Point 2)))
    (p := fun p : Point 2 × Point 2 => p.1 ≠ p.2) (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine h.mpr (.of_forall fun x => ?_)
  have hx : ∀ᵐ y : Point 2, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
  exact hx.mono fun y hy => Ne.symm hy

variable (W : World ν η U v)
include W

/-- The leg of a window as an integral of the magnetic profile. -/
theorem leg_profile (hb : Leg t b) (hx : ‖x‖ < t) : (Integrable fun q => b q*profile ν (U:Filter ι) v .magnetic (q-x)) ∧
    gaze ν U v (fun _ : Unit => b) armLabel (fun _ => x) = ∫ q, b q*profile ν (U:Filter ι) v .magnetic (q-x) := by
  have hi := (good_leg W hb).integrable _ (spots_one hx)
  have e (q : Point 2) : b q*value ν (U:Filter ι) v armLabel (Sum.elim (fun _ => q) fun _ => x) =
      b q*profile ν (U:Filter ι) v .magnetic (q-x) := by
    by_cases hq : b q = 0
    · rw [hq,zero_mul,zero_mul]
    · exact congrArg (b q*·) (pair_word W.joint .magnetic (leg_ne hb hq hx) (by
        funext j; rcases j with j | j <;> rfl))
  constructor
  · have h := (volume_preserving_funUnique Unit (Point 2)).integrable_comp_emb
      (MeasurableEquiv.funUnique Unit (Point 2)).measurableEmbedding
      (g := fun q => b q*value ν (U:Filter ι) v armLabel (Sum.elim (fun _ => q) fun _ => x))
    refine (h.mp (hi.congr (.of_forall fun X => ?_))).congr (.of_forall e)
    simp only [weighted,Fintype.prod_unique,Sum.elim_inl]
    rfl
  · rw [leg_integral]
    exact integral_congr_ae (.of_forall e)

theorem arm_integrable (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y) :
    Integrable fun q => b q*tripod ν U v x q y := by
  have hi := (good_arm W hb).integrable _ (spots_two hx hy hxy)
  have h := (volume_preserving_funUnique Unit (Point 2)).integrable_comp_emb
    (MeasurableEquiv.funUnique Unit (Point 2)).measurableEmbedding (g := fun q => b q*tripod ν U v x q y)
  refine h.mp (hi.congr (.of_forall fun X => ?_))
  simp only [weighted,Fintype.prod_unique,Sum.elim_inl]
  let e : Unit ⊕ Fin 2 ≃ Fin 2 ⊕ Unit := ⟨Sum.elim (fun _ => .inl 1) ![.inl 0,.inr ()],
    Sum.elim ![.inr 0,.inl ()] fun _ => .inr 1,fun j => by rcases j with j | j; rfl; fin_cases j <;> rfl,
    fun j => by rcases j with j | j; fin_cases j <;> rfl; rfl⟩
  have h₁ : crossLabel ∘ e = armLabels := by funext j; rcases j with j | j; rfl; fin_cases j <;> rfl
  have h₂ : (Sum.elim ![x,X ()] fun _ : Unit => y) ∘ e = Sum.elim X ![x,y] := by
    funext j; rcases j with j | j; rfl; fin_cases j <;> rfl
  have h := value_relabel (ν := ν) (U := U) (v := v) e crossLabel (Sum.elim ![x,X ()] fun _ => y)
  rw [h₁,h₂] at h
  rw [h]
  rfl

/-- The pair of legs as an integral over the product. -/
theorem legs_product (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) :
    Integrable (fun p : Point 2 × Point 2 => a p.1*b p.2*tripod ν U v p.1 p.2 x) (volume.prod volume) ∧
      legsValue ν U v a b x = ∫ p : Point 2 × Point 2, a p.1*b p.2*tripod ν U v p.1 p.2 x ∂volume.prod volume := by
  let e := MeasurableEquiv.finTwoArrow (α := Point 2)
  have he : MeasurePreserving e volume (volume.prod volume) := volume_preserving_finTwoArrow (Point 2)
  have hi : Integrable fun X : Fin 2 → Point 2 => a (X 0)*b (X 1)*tripod ν U v (X 0) (X 1) x := by
    refine ((good_legs W ha hb).integrable _ (spots_one hx)).congr (.of_forall fun X => ?_)
    simp only [weighted,Fin.prod_univ_two,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,tripod]
    congr 2
    funext j; rcases j with j | j; fin_cases j <;> rfl; rfl
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mp hi,?_⟩
  rw [legs_integral]
  exact he.integral_comp e.measurableEmbedding fun p : Point 2 × Point 2 => a p.1*b p.2*tripod ν U v p.1 p.2 x

/-- The arm of a against the leg of b. -/
theorem arm_exchange (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y) :
    (∫ q, a q*tripod ν U v x q y)*(∫ q, b q*profile ν (U:Filter ι) v .magnetic (q-y)) ≤
      (∫ q, b q*tripod ν U v x q y)*(∫ q, a q*profile ν (U:Filter ι) v .magnetic (q-y)) +
        legsValue ν U v a b y*profile ν (U:Filter ι) v .magnetic (x-y) := by
  let G := fun q => profile ν (U:Filter ι) v .magnetic (q-y)
  have i₁ := (arm_integrable W ha hx hy hxy).mul_prod (leg_profile W hb hy).1
  have i₂ := (leg_profile W ha hy).1.mul_prod (arm_integrable W hb hx hy hxy)
  obtain ⟨i₃,e₃⟩ := legs_product W ha hb hy
  rw [mul_comm (∫ q, b q*tripod ν U v x q y),e₃,← integral_prod_mul,← integral_prod_mul,← integral_mul_const,
    ← integral_add i₂ (i₃.mul_const _)]
  refine integral_mono_ae i₁ (i₂.add (i₃.mul_const _)) (ae_off_diagonal.mono fun p hp => ?_)
  simp only
  by_cases h₁ : a p.1 = 0
  · simp only [h₁,zero_mul,add_zero,le_refl]
  by_cases h₂ : b p.2 = 0
  · simp only [h₂,zero_mul,mul_zero,add_zero,le_refl]
  have n₁ : p.1 ≠ x := leg_ne ha h₁ hx
  have n₂ : p.2 ≠ x := leg_ne hb h₂ hx
  have n₃ : p.1 ≠ y := leg_ne ha h₁ hy
  have n₄ : p.2 ≠ y := leg_ne hb h₂ hy
  have h := tripod_triangle W (p := x) (q := p.1) (u := p.2) (x := y) n₁.symm hxy n₃ n₂.symm hp n₄
  have h₃ := mul_le_mul_of_nonneg_left h (mul_nonneg (ha.nonneg p.1) (hb.nonneg p.2))
  refine le_of_eq_of_le ?_ (h₃.trans_eq ?_) <;> ring

/-- Two equal legs are controlled by one arm. -/
theorem arm_lower (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y) :
    legsValue ν U v b b y*profile ν (U:Filter ι) v .magnetic (x-y) ≤
      2*((∫ q, b q*tripod ν U v x q y)*(∫ q, b q*profile ν (U:Filter ι) v .magnetic (q-y))) := by
  have i₁ := (arm_integrable W hb hx hy hxy).mul_prod (leg_profile W hb hy).1
  have i₂ := (leg_profile W hb hy).1.mul_prod (arm_integrable W hb hx hy hxy)
  obtain ⟨i₃,e₃⟩ := legs_product W hb hb hy
  rw [two_mul]
  nth_rw 2 [mul_comm (∫ q, b q*tripod ν U v x q y)]
  rw [e₃,← integral_prod_mul,← integral_prod_mul,← integral_mul_const,← integral_add i₁ i₂]
  refine integral_mono_ae (i₃.mul_const _) (i₁.add i₂) (ae_off_diagonal.mono fun p hp => ?_)
  simp only
  by_cases h₁ : b p.1 = 0
  · simp only [h₁,zero_mul,add_zero,le_refl]
  by_cases h₂ : b p.2 = 0
  · simp only [h₂,zero_mul,mul_zero,add_zero,le_refl]
  have n₁ : p.1 ≠ x := leg_ne hb h₁ hx
  have n₂ : p.2 ≠ x := leg_ne hb h₂ hx
  have n₃ : p.1 ≠ y := leg_ne hb h₁ hy
  have n₄ : p.2 ≠ y := leg_ne hb h₂ hy
  have h := tripod_triangle W (p := p.1) (q := p.2) (u := x) (x := y) hp n₃ n₄ n₁ n₂ hxy
  rw [tripod_comm x p.1 y,tripod_comm x p.2 y] at h
  have h₃ := mul_le_mul_of_nonneg_left h (mul_nonneg (hb.nonneg p.1) (hb.nonneg p.2))
  refine le_of_eq_of_le ?_ (h₃.trans_eq ?_) <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
