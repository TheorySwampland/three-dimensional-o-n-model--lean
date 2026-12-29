module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Plan
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The price of one report table. Its functional is a noise average of a
table function; beyond a large box of table values the average is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical MeasureTheory Filter
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Posterior
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Fixed.Construction.Mesh.Grid (dimension twelfth noiseMoment noise)
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law

variable {I : Type} [Fintype I] {T : Table I} {μ : FieldLaw 2} {c B M L R : ℝ} {w : Weight I}

/-- Real square-integrable functionals as complex ones. -/
def complexify (μ : FieldLaw 2) : Space μ →L[ℝ] Lp ℂ 2 μ.toMeasure := Complex.ofRealCLM.compLpL 2 μ.toMeasure

theorem complexify_ae (Y : Space μ) : ⇑(complexify μ Y) =ᵐ[μ.toMeasure] fun w => (Y w : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL Y

theorem complexify_norm (Y : Space μ) : ‖complexify μ Y‖ = ‖Y‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (complexify_ae Y)]
  congr 1
  exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y))
    (Lp.aestronglyMeasurable Y) (.of_forall fun w => Complex.norm_real _)

/-- The functional is bounded by m on the phases of all signals of the table. -/
def Tested (T : Table I) (μ : FieldLaw 2) (l : Lp ℂ 2 μ.toMeasure →L[ℝ] ℝ) (m : ℝ) : Prop :=
  ∀ (θ : I × Fin 2 → ℝ) (α : ℝ) (v : Lp ℂ 2 μ.toMeasure),
    (⇑v =ᵐ[μ.toMeasure] fun w => Complex.exp (Complex.I * (α + ∑ u, θ u * T.S u w : ℝ))) → |l v| ≤ m

/-- The volume price of the box of table values. -/
def bulk (I : Type) [Fintype I] (c B R : ℝ) : ℝ :=
  mixedCost c B * (2*dimension I*R^2)^3 * (2*R)^Fintype.card (I × Fin 2)

/-- The cost of the table values outside the box, before division by a power of its size. -/
def waste (I : Type) [Fintype I] (c B : ℝ) : ℝ :=
  mixedCost c B * (5*dimension I)^6 * (1 + Fintype.card (I × Fin 2) * √(momentCost c B 24) +
    Fintype.card (I × Fin 2) * noiseMoment)

open scoped Classical in
private def cut (R : ℝ) (g : (I × Fin 2 → ℝ) → ℝ) (y : I × Fin 2 → ℝ) : ℝ :=
  if ∀ u, |y u| ≤ R then g y else 0

private theorem cut_measurable {g : (I × Fin 2 → ℝ) → ℝ} (hg : Measurable g) (R : ℝ) :
    Measurable (cut R g) := by
  classical
  refine Measurable.ite ?_ hg measurable_const
  rw [show {y : I × Fin 2 → ℝ | ∀ u, |y u| ≤ R} = ⋂ u, {y | |y u| ≤ R} by ext; simp]
  exact MeasurableSet.iInter fun u => measurableSet_le ((measurable_pi_apply u).abs) measurable_const

variable (h : T.Valid μ c B)
include h

private theorem cut_bound (hR : 1 ≤ R) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (y : I × Fin 2 → ℝ) :
    |cut R (fun y => mixed μ T.S T.V y n i b) y| ≤ mixedCost c B * (2*dimension I*R^2)^3 := by
  classical
  have hc := mixedCost_pos h.rate h.bound
  have hd := Grid.dimension_pos I
  unfold cut
  split_ifs with hy
  · refine (mixed_bound h.rate h.bound h.signal h.velocity y n i b).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos y).le ?_ 3) hc.le)
    have h₁ : (∑ u, y u^2) ≤ Fintype.card (I × Fin 2) * R^2 := by
      refine (Finset.sum_le_sum (g := fun _ => R^2) fun u _ => ?_).trans_eq (by simp)
      exact sq_le_sq' (abs_le.mp (hy u)).1 (abs_le.mp (hy u)).2
    have hR₂ : 1 ≤ R^2 := one_le_pow₀ hR
    have hn : (0:ℝ) ≤ Fintype.card (I × Fin 2) := Nat.cast_nonneg _
    unfold size dimension
    nlinarith only [h₁,mul_nonneg hn (sub_nonneg.mpr hR₂),hR₂]
  · rw [abs_zero]
    positivity

private theorem cut_error (hR : 1 ≤ R) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) (y : I × Fin 2 → ℝ) :
    |mixed μ T.S T.V y n i b - cut R (fun y => mixed μ T.S T.V y n i b) y| ≤
      mixedCost c B * R⁻¹^6 * size y^6 := by
  classical
  have hc := mixedCost_pos h.rate h.bound
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  unfold cut
  split_ifs with hy
  · rw [sub_self,abs_zero]
    have := size_pos y
    positivity
  · rw [sub_zero]
    push Not at hy
    obtain ⟨u,hu⟩ := hy
    have h₁ : R^2 ≤ size y := (pow_le_pow_left₀ hR₀.le hu.le 2).trans (by rw [sq_abs]; exact sq_le_size y u)
    refine (mixed_bound h.rate h.bound h.signal h.velocity y n i b).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h₂ : (R^2)^3 ≤ size y^3 := pow_le_pow_left₀ (by positivity) h₁ 3
    have hs := pow_pos (size_pos y) 3
    calc
      size y^3 = R⁻¹^6 * ((R^2)^3 * size y^3) := by field_simp
      _ ≤ R⁻¹^6 * (size y^3 * size y^3) := by gcongr
      _ = _ := by ring

omit [Fintype I] in
private theorem powers (u : I × Fin 2) :
    ∃ Z : Space μ, (⇑Z =ᵐ[μ.toMeasure] fun w => T.S u w^12) ∧ ‖Z‖ ≤ √(momentCost c B 24) := by
  obtain ⟨hi,hb⟩ := (h.signal u).abs_moment h.rate h.bound 24
  have hm : Measurable (T.S u) := (h.signal u).measurable
  have hp : MemLp (fun w => T.S u w^12) 2 μ.toMeasure := by
    refine (memLp_two_iff_integrable_sq (hm.pow_const 12).aestronglyMeasurable).mpr (hi.congr ?_)
    refine .of_forall fun w => ?_
    change |T.S u w|^24 = (T.S u w^12)^2
    rw [← pow_mul,Even.pow_abs (by decide)]
  refine ⟨hp.toLp _,hp.coeFn_toLp,Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_sq_toLp]
  refine (integral_congr_ae (.of_forall fun w => ?_)).trans_le hb
  rw [← pow_mul,Even.pow_abs (by decide)]

theorem read_price (hR : 1 ≤ R) (l : Lp ℂ 2 μ.toMeasure →L[ℝ] ℝ) {m : ℝ} (hm₀ : 0 ≤ m)
    (hl : Tested T μ l m) (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) {Y : Space μ}
    (hY : ⇑Y =ᵐ[μ.toMeasure] T.read μ n i b) :
    |l (complexify μ Y)| ≤ bulk I c B R * m + ‖l‖ * (R⁻¹^6 * waste I c B) := by
  have hc := mixedCost_pos h.rate h.bound
  have hd := Grid.dimension_pos I
  have hne : Nonempty I := ⟨T.root⟩
  let g (y : I × Fin 2 → ℝ) := mixed μ T.S T.V y n i b
  have hg : Measurable g := measurable_mixed μ (fun u => (h.signal u).measurable)
    (fun j a k => (h.velocity j a k).measurable) n i b
  let A := mixedCost c B * (2*dimension I*R^2)^3
  have hA : 0 ≤ A := by unfold A; positivity
  let f (w : Field 2) := ∫ ξ, cut R g (fun u => T.S u w + ξ u) ∂noise I
  have hS : Measurable fun w : Field 2 => fun u => T.S u w := Measurable.of_eval fun u => (h.signal u).measurable
  have hf : Measurable f := by
    have hh : Measurable fun q : Field 2 × (I × Fin 2 → ℝ) => cut R g (fun u => T.S u q.1 + q.2 u) :=
      (cut_measurable hg R).comp ((hS.comp measurable_fst).add measurable_snd)
    exact (hh.stronglyMeasurable.integral_prod_right' (ν := noise I)).measurable
  have hf₁ (w : Field 2) : |f w| ≤ A := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun ξ => ?_)).trans_eq (by rw [probReal_univ,mul_one])
    exact (Real.norm_eq_abs _).trans_le (cut_bound h hR n i b _)
  have hv : MemLp (fun w => (f w : ℂ)) 2 μ.toMeasure :=
    MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable A
      (.of_forall fun w => by rw [Complex.norm_real]; exact hf₁ w)
  let v := hv.toLp _
  have h₁ : |l v| ≤ bulk I c B R * m := by
    refine (hull (fun u => (h.signal u).measurable) l hm₀ hl (cut_measurable hg R) (cut_bound h hR n i b)
      (fun y hy u => ?_) (zero_le_one.trans hR) hv.coeFn_toLp)
    classical
    by_contra hu
    refine hy ?_
    unfold cut
    exact ite_eq_right fun hall => hu (hall u)
  have h₂ : ‖complexify μ Y - v‖ ≤ R⁻¹^6 * waste I c B := by
    choose Z hZ hZ' using powers h
    let D : ℝ := Fintype.card (I × Fin 2)
    have hD : 0 ≤ D := Nat.cast_nonneg _
    have hno := Grid.noiseMoment_nonneg
    let a := mixedCost c B * R⁻¹^6 * (5*dimension I)^6
    have ha : 0 ≤ a := by unfold a; positivity
    let G : Space μ := a • ((1+D*noiseMoment) • constant μ + ∑ u, Z u)
    have hG : ⇑G =ᵐ[μ.toMeasure] fun w => a * (1 + twelfth (fun u => T.S u w) + D*noiseMoment) := by
      filter_upwards [Lp.coeFn_smul a ((1+D*noiseMoment) • constant μ + ∑ u, Z u),
        Lp.coeFn_add ((1+D*noiseMoment) • constant μ) (∑ u, Z u),
        Lp.coeFn_smul (1+D*noiseMoment) (constant μ),constant_ae μ,Lp.coeFn_finsetSum Finset.univ Z,
        ae_all_iff.mpr hZ] with w h₁ h₂ h₃ h₄ h₅ h₆
      rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,h₄,h₅,Finset.sum_apply]
      simp only [h₆,smul_eq_mul,mul_one,twelfth]
      ring
    have hGn : ‖G‖ ≤ a * (1 + D * √(momentCost c B 24) + D*noiseMoment) := by
      rw [norm_smul,Real.norm_of_nonneg ha]
      refine mul_le_mul_of_nonneg_left ?_ ha
      have h₁ : ‖(1+D*noiseMoment) • constant μ‖ = 1+D*noiseMoment := by
        rw [norm_smul,norm_constant,mul_one,Real.norm_of_nonneg (by positivity)]
      have h₂ : ‖∑ u, Z u‖ ≤ D * √(momentCost c B 24) :=
        (norm_sum_le_of_le _ fun u _ => hZ' u).trans_eq (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
      refine (norm_add_le _ _).trans ?_
      rw [h₁]
      linarith only [h₂]
    have hpoint (w : Field 2) : |T.read μ n i b w - f w| ≤
        a * (1 + twelfth (fun u => T.S u w) + D*noiseMoment) := by
      let x (u : I × Fin 2) := T.S u w
      obtain ⟨hni,hne⟩ := Grid.noise_integral I
      have hmaj : Integrable (fun ξ => a * (1 + twelfth x + twelfth ξ)) (noise I) :=
        ((integrable_const (1+twelfth x)).add hni).const_mul a
      have hle (ξ : I × Fin 2 → ℝ) : |g (fun u => x u + ξ u) - cut R g (fun u => x u + ξ u)| ≤
          a * (1 + twelfth x + twelfth ξ) := by
        refine (cut_error h hR n i b _).trans ?_
        unfold a
        rw [mul_assoc (mixedCost c B * R⁻¹^6)]
        exact mul_le_mul_of_nonneg_left (Grid.size_six x ξ) (by positivity)
      have hgi : Integrable (fun ξ => g (fun u => x u + ξ u)) (noise I) := by
        have hsq : Integrable (fun ξ => g (fun u => x u + ξ u)^2) (noise I) := by
          have hm : Integrable (fun ξ => mixedCost c B^2 * (5*dimension I)^6 * (1 + twelfth x + twelfth ξ))
              (noise I) := ((integrable_const (1+twelfth x)).add hni).const_mul _
          exact hm.mono_nonneg ((hg.comp (measurable_const.add measurable_id)).pow_const 2).aestronglyMeasurable
            (.of_forall fun _ => sq_nonneg _)
            (.of_forall (mixed_sq_noise h.rate h.bound h.signal h.velocity n i b x))
        exact ((memLp_two_iff_integrable_sq
          (hg.comp (measurable_const.add measurable_id)).aestronglyMeasurable).mpr hsq).integrable one_le_two
      have hci : Integrable (fun ξ => cut R g (fun u => x u + ξ u)) (noise I) :=
        Integrable.of_bound ((cut_measurable hg R).comp (measurable_const.add measurable_id)).aestronglyMeasurable
          A (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (cut_bound h hR n i b _))
      have he : T.read μ n i b w - f w = ∫ ξ, (g (fun u => x u + ξ u) - cut R g (fun u => x u + ξ u)) ∂noise I :=
        (integral_sub hgi hci).symm
      rw [he,← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hmaj (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (hle ξ))).trans_eq ?_
      rw [integral_const_mul,integral_add (integrable_const _) hni,integral_const,probReal_univ,one_smul,hne]
    have hnorm : ‖complexify μ Y - v‖ ≤ ‖G‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub (complexify μ Y) v,complexify_ae Y,hY,hv.coeFn_toLp,hG] with w h₁ h₂ h₃ h₄ h₅
      rw [h₁,Pi.sub_apply,h₂,h₃,h₄,h₅,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact (hpoint w).trans (le_abs_self _)
    refine (hnorm.trans hGn).trans_eq ?_
    unfold a waste
    ring
  have h₃ : l (complexify μ Y) = l v + l (complexify μ Y - v) := by rw [← map_add,add_sub_cancel]
  rw [h₃]
  exact (abs_add_le _ _).trans (add_le_add h₁ ((l.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
