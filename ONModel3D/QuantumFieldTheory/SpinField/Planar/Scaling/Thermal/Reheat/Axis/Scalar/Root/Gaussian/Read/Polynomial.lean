module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Continuous
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Under a law with a uniform Gaussian control a continuous square integrable
function of finitely many coordinates is close to a polynomial in first
moment. For laws which converge jointly the roots of the approximating laws
are close to one polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Filter MeasureTheory
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Fixed.Construction.Posterior (Controlled)
open Stress.Fixed.Construction.Displacement.Approximation (Values fit_continuous)
open Stress.Shear.Net.Law.Limit
open scoped OnePoint Topology

variable {D : Type} [Fintype D] {q : ProbabilityMeasure (D → ℝ)} {c B ε : ℝ}

private theorem exp_norm (y : D → ℝ) :
    Real.exp (c * ‖y‖^2) ≤ 1 + ∑ j, Real.exp (c * (y j)^2) := by
  have hs : ∀ j, 0 ≤ Real.exp (c * (y j)^2) := fun _ => (Real.exp_pos _).le
  rcases isEmpty_or_nonempty D with hm | hm
  · have : y = 0 := Subsingleton.elim _ _
    simp [this]
  · obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖y i‖) Finset.univ_nonempty
    have he : ‖y‖ = ‖y i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _))
      (norm_le_pi_norm y i)
    rw [he,Real.norm_eq_abs,sq_abs]
    linarith [Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)]

private theorem exp_integral (hq : ∀ i, Controlled q c B (fun x => x i)) :
    Integrable (fun x : D → ℝ => Real.exp (c * ‖x‖^2)) q.toMeasure ∧
      (∫ x, Real.exp (c * ‖x‖^2) ∂q.toMeasure) ≤ 1 + Fintype.card D * B := by
  have hi : Integrable (fun x : D → ℝ => 1 + ∑ j, Real.exp (c * (x j)^2)) q.toMeasure :=
    (integrable_const _).add (integrable_finsetSum _ fun j _ => (hq j).integrable_exp)
  have hm : Measurable fun x : D → ℝ => Real.exp (c * ‖x‖^2) := by fun_prop
  refine ⟨hi.mono_nonneg hm.aestronglyMeasurable (.of_forall fun _ => (Real.exp_pos _).le)
    (.of_forall exp_norm),?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le) hi
    (.of_forall exp_norm)).trans ?_
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => (hq j).integrable_exp),
    integral_finsetSum _ fun j _ => (hq j).integrable_exp,integral_const,probReal_univ,one_smul]
  have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hq j).exp
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  linarith

private def clip (R x : ℝ) : ℝ := max (-R) (min R x)

private theorem clip_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_error {R : ℝ} (hR : 0 < R) (x : ℝ) : |x - clip R x| ≤ x^2 / R := by
  unfold clip
  rcases le_total R x with h | h
  · rw [min_eq_left h,max_eq_right (by linarith),abs_of_nonneg (by linarith),le_div_iff₀ hR]
    nlinarith
  rw [min_eq_right h]
  rcases le_total (-R) x with h' | h'
  · rw [max_eq_right h',sub_self,abs_zero]
    positivity
  · rw [max_eq_left h',abs_of_nonpos (by linarith),le_div_iff₀ hR]
    nlinarith

theorem approximate (hc : 0 < c) (hB : 0 ≤ B) (hq : ∀ i, Controlled q c B (fun x => x i))
    {g : (D → ℝ) → ℝ} (hg : Continuous g) (hi : Integrable (fun x => g x^2) q.toMeasure)
    (hε : 0 < ε) : ∃ P : MvPolynomial D ℝ,
      (∫ x, |g x - MvPolynomial.eval x P| ∂q.toMeasure) ≤ ε := by
  let V := ∫ x, g x^2 ∂q.toMeasure
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  let R := 2*(V+1)/ε
  have hR : 0 < R := by unfold R; positivity
  let A := 1 + Fintype.card D * B
  have hA : 0 < A := by unfold A; positivity
  let e := Fintype.equivFin D
  let f (y : Values (Fintype.card D)) : ℝ := clip R (g (y ∘ e)) / R
  have hf : Continuous f := by
    refine Continuous.div_const (continuous_const.max (continuous_const.min (hg.comp ?_))) _
    exact continuous_pi fun i => continuous_apply (e i)
  have hf' (y) : |f y| ≤ 1 := by
    rw [abs_div,abs_of_pos hR,div_le_one hR]
    exact clip_abs hR.le _
  obtain ⟨p,hp⟩ := fit_continuous hf hf' c hc (ε/(2*R*A)) (by positivity)
  let P := MvPolynomial.C R * MvPolynomial.rename e.symm p
  have heval (x : D → ℝ) : MvPolynomial.eval x P = R * MvPolynomial.eval (x ∘ e.symm) p := by
    simp only [P,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_rename]
  have hle (x : D → ℝ) : |g x - MvPolynomial.eval x P| ≤
      g x^2 / R + ε/(2*A) * Real.exp (c * ‖x‖^2) := by
    have h₁ := clip_error hR (g x)
    have h₂ := hp (x ∘ e.symm)
    have hn : ‖x ∘ e.symm‖ = ‖x‖ := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        norm_le_pi_norm x _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
      have := norm_le_pi_norm (x ∘ e.symm) (e i)
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using this
    have hx : (x ∘ e.symm) ∘ e = x := by funext i; simp
    rw [hn] at h₂
    simp only [f,hx] at h₂
    have h₃ : |clip R (g x) - MvPolynomial.eval x P| ≤ ε/(2*A) * Real.exp (c * ‖x‖^2) := by
      rw [heval,show clip R (g x) - R * MvPolynomial.eval (x ∘ e.symm) p =
        R * (clip R (g x) / R - MvPolynomial.eval (x ∘ e.symm) p) by field_simp,
        abs_mul,abs_of_pos hR]
      refine (mul_le_mul_of_nonneg_left h₂ hR.le).trans_eq ?_
      field_simp
    exact (abs_sub_le _ (clip R (g x)) _).trans (add_le_add h₁ h₃)
  obtain ⟨hj,hj'⟩ := exp_integral hq
  refine ⟨P,(integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((hi.div_const R).add (hj.const_mul _)) (.of_forall hle)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.div_const R) (hj.const_mul _),integral_div,integral_const_mul]
  have h₁ : V/R ≤ ε/2 := by
    unfold R
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have h₂ : ε/(2*A) * ∫ x, Real.exp (c * ‖x‖^2) ∂q.toMeasure ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_left hj' (by positivity)).trans_eq ?_
    change ε/(2*A) * A = _
    field_simp
  change V/R + _ ≤ _
  linarith

theorem polynomial_tame {P : Stage → ProbabilityMeasure (D → ℝ)} (h : Path P c B)
    (p : MvPolynomial D ℝ) : Tame P (fun _ x => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using Tame.constant P a
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul (h.tame i)

variable {I : Type} [Fintype I] {q : ProbabilityMeasure (Data I)}

/-- The root under a fixed controlled law. -/
theorem root_regular (hc : 0 < c) (hB : 1 ≤ B) (hq : ∀ i, Controlled q c B (fun x => x i))
    (T : Grid.Table I) (M : ℝ) (w : Weight I) : Continuous (root q T M w) ∧
      Integrable (fun x => root q T M w x^2) q.toMeasure := by
  have h : Joint (fun _ : ℕ => q) q := ⟨tendsto_const_nhds,c,B,hc,hB,hq,.of_forall fun _ => hq⟩
  obtain ⟨P,c,B,hP,hq,hp⟩ := h.path
  have ht := hP.root_tame T M (w := fun _ => w) fun _ _ _ _ _ => continuous_const
  constructor
  · have := ht.continuous.comp ((continuous_const (y := (∞ : Stage))).prodMk continuous_id)
    rw [← hq]
    exact this
  · obtain ⟨V,hV⟩ := ht.moment {∞} isCompact_singleton 2
    have := (hV ∞ rfl).1
    simp only [sq_abs,hq] at this
    exact this

/-- One polynomial is close to the roots under all late laws. It depends only
on the limiting law. -/
theorem root_polynomial (q : ProbabilityMeasure (Data I)) (T : Grid.Table I) (M : ℝ)
    (w : Weight I) (hε : 0 < ε) : ∃ P : MvPolynomial (Key I) ℝ,
      ∀ p : ℕ → ProbabilityMeasure (Data I), Joint p q → ∀ᶠ j in atTop,
        (∫ x, |root (p j) T M w x - MvPolynomial.eval x P| ∂(p j).toMeasure) ≤ ε := by
  by_cases he : ∃ p, Joint p q
  swap
  · exact ⟨0,fun p hp => (he ⟨p,hp⟩).elim⟩
  obtain ⟨p₀,h₀⟩ := he
  obtain ⟨c,B,hc,hB,hb,_⟩ := h₀.bounded
  obtain ⟨hg,hi⟩ := root_regular hc hB hb T M w
  obtain ⟨p',hp'⟩ := approximate hc (zero_le_one.trans hB) hb hg hi (half_pos hε)
  refine ⟨p',fun p h => ?_⟩
  obtain ⟨P,c,B,hP,hq,hp⟩ := h.path
  have ht := hP.root_tame T M (w := fun _ => w) fun _ _ _ _ _ => continuous_const
  have hl := hP.tendsto_integral (ht.sub (polynomial_tame hP p')).abs
  rw [hq] at hl
  filter_upwards [hl.eventually_le_const (hp'.trans_lt (half_lt_self hε)),hp] with j hj he
  rwa [he] at hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
