module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Table
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The price of a whole report plan: finite sums over the tuples of a
table, the subtraction of the mean, and the average over the tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical MeasureTheory Filter
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Posterior
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Fixed.Construction.Mesh.Grid (dimension)
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law
open QFTInfra.Foundation
open scoped InnerProductSpace

variable {μ : FieldLaw 2} {l : Lp ℂ 2 μ.toMeasure →L[ℝ] ℝ} {C D : ℝ} {X Z : Field 2 → ℝ}

private def Paid (l : Lp ℂ 2 μ.toMeasure →L[ℝ] ℝ) (C : ℝ) (X : Field 2 → ℝ) : Prop :=
  ∃ Y : Space μ, (⇑Y =ᵐ[μ.toMeasure] X) ∧ |l (complexify μ Y)| ≤ C

private theorem Paid.mono (h : Paid l C X) (hb : C ≤ D) : Paid l D X := by
  obtain ⟨Y,he,hv⟩ := h
  exact ⟨Y,he,hv.trans hb⟩

private theorem Paid.zero (hc : 0 ≤ C) : Paid l C (fun _ => 0) :=
  ⟨0,Lp.coeFn_zero _ _ _,by rwa [map_zero,map_zero,abs_zero]⟩

private theorem Paid.add (h : Paid l C X) (g : Paid l D Z) : Paid l (C+D) (fun w => X w + Z w) := by
  obtain ⟨Y,he,hb⟩ := h
  obtain ⟨W,hh,hd⟩ := g
  refine ⟨Y+W,?_,?_⟩
  · filter_upwards [he,hh,Lp.coeFn_add Y W] with w h₁ h₂ h₃
    rw [h₃,Pi.add_apply,h₁,h₂]
  · rw [map_add,map_add]
    exact (abs_add_le _ _).trans (add_le_add hb hd)

private theorem Paid.mul {a : ℝ} (h : Paid l C X) (ha : |a| ≤ D) : Paid l (D*C) (fun w => a * X w) := by
  obtain ⟨Y,he,hb⟩ := h
  refine ⟨a • Y,?_,?_⟩
  · filter_upwards [he,Lp.coeFn_smul a Y] with w h₁ h₂
    rw [h₂,Pi.smul_apply,h₁,smul_eq_mul]
  · rw [map_smul,map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem Paid.sum {J : Type} [Fintype J] {W : J → Field 2 → ℝ} (h : ∀ j, Paid l C (W j)) :
    Paid l (Fintype.card J * C) (fun w => ∑ j, W j w) := by
  choose Y he hb using h
  refine ⟨∑ j, Y j,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr he,Lp.coeFn_finsetSum Finset.univ Y] with w h₁ h₂
    rw [h₂,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => h₁ j
  · rw [map_sum,map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {I : Type} [Fintype I] {T : Table I} {c B M L R : ℝ} {w : Weight I}

/-- Number of tuples and directions, with the common bound of the weights. -/
def tuples (I : Type) [Fintype I] (M L : ℝ) : ℝ := dimension I^3 * ((6:ℝ)^3 * (L*M^3))

private theorem layer_paid (hM : 0 ≤ M) (hL : 0 ≤ L) (hw : Response.Root.Bounded T.layout M L w)
    (hC : 0 ≤ C) (h : ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis), Paid l C (T.read μ n i b))
    (n : ℕ) (hn : n ≤ 3) : Paid l (tuples I M L * C) (T.layer μ M w n) := by
  classical
  have h₁ (i : Fin n → I) : Paid l ((6:ℝ)^3 * ((L*M^3) * C))
      (fun ω => if Grid.Included T.layout M n i then
        ∑ b : Fin n → Axis, w n i b * T.read μ n i b ω else 0) := by
    by_cases hi : Grid.Included T.layout M n i
    · simp only [ite_eq_left hi]
      refine (Paid.sum fun b => (h n i b).mul (hw n hn i hi b)).mono
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,show (Fintype.card Axis : ℝ) = 6 by norm_num [Axis]]
      exact pow_le_pow_right₀ (by norm_num) hn
    · simp only [ite_eq_right hi]
      exact Paid.zero (by positivity)
  have h₂ := (Paid.sum h₁).mono (D := dimension I^3 * ((6:ℝ)^3 * ((L*M^3) * C)))
    (mul_le_mul_of_nonneg_right (by
      rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Grid.card_le_dimension I) n).trans
        (pow_le_pow_right₀ (Grid.one_le_dimension I) hn)) (by positivity))
  have h₃ : |(n.factorial : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  exact (h₂.mul h₃).mono (by unfold tuples; exact le_of_eq (by ring))

/-- The price of one centred table reading. -/
theorem reading_price (h : T.Valid μ c B) (hm : FirstZero.RegularLaw μ) {x : Point 2} {r : ℝ}
    (hs : T.Supported x r) (hM : 0 ≤ M) (hL : 0 ≤ L) (hw : Response.Root.Bounded T.layout M L w)
    (hR : 1 ≤ R) {m : ℝ} (hm₀ : 0 ≤ m) (hl : Tested T μ l m) :
    |l (complexify μ (reading μ T M w))| ≤
      2 * (tuples I M L * (bulk I c B R * m + ‖l‖ * (R⁻¹^6 * waste I c B))) + 2 * layerCost I c B M L * m := by
  let C := bulk I c B R * m + ‖l‖ * (R⁻¹^6 * waste I c B)
  have hread (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) : Paid l C (T.read μ n i b) :=
    ⟨(h.memLp n i b).toLp _,(h.memLp n i b).coeFn_toLp,
      read_price h hR l hm₀ hl n i b (h.memLp n i b).coeFn_toLp⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hread 0 Fin.elim0 Fin.elim0).choose_spec.2
  obtain ⟨Y,hY,hb⟩ := (layer_paid hM hL hw hC hread 2 (by decide)).add (layer_paid hM hL hw hC hread 3 le_rfl)
  have hlift : lift μ (T.rootRead μ M w) = Y := lift_eq hY
  have hn : ‖Y‖ ≤ 2 * layerCost I c B M L := hlift ▸ (h.realizes_root hm hs hM hL hw).properties.2.2
  have h₁ : |l (complexify μ (constant μ))| ≤ m := by
    refine hl 0 0 _ ?_
    filter_upwards [complexify_ae (constant μ),constant_ae μ] with w h₁ h₂
    rw [h₁,h₂]
    simp
  rw [reading,hlift,center,map_sub,map_sub,map_smul,map_smul,smul_eq_mul]
  refine (abs_sub _ _).trans (add_le_add (hb.trans_eq (two_mul _).symm) ?_)
  rw [abs_mul]
  refine mul_le_mul ((abs_real_inner_le_norm _ _).trans ?_) h₁ (abs_nonneg _) (by
    have := layerCost_nonneg I h.rate h.bound hM hL
    positivity)
  rwa [norm_constant,one_mul]

/-- The price of a plan of tables. -/
theorem plan_price {A : Type} [MeasurableSpace A] {D : A → Table I} {x : Point 2} {r : ℝ} {w : A → Weight I}
    (h : ValidPlan μ D x r c B M L w) (hm : FirstZero.RegularLaw μ) (P : Measure A)
    [IsProbabilityMeasure P] (t : ℝ) (hR : 1 ≤ R) {m : ℝ} (hm₀ : 0 ≤ m) (hl : ∀ a, Tested (D a) μ l m) :
    |l (complexify μ (plan μ P D M t w))| ≤ |t| *
      (2 * (tuples I M L * (bulk I c B R * m + ‖l‖ * (R⁻¹^6 * waste I c B))) + 2 * layerCost I c B M L * m) := by
  let F := l.comp (complexify μ)
  have hi := (h.average_bound hm P).1
  change |F (t • ∫ a, reading μ (D a) M (w a) ∂P)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,← F.integral_comp_comm hi]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (.of_forall fun a => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  exact (Real.norm_eq_abs _).trans_le
    (reading_price (h.valid a) hm (h.supported a) h.scale h.limit (h.bounded a) hR hm₀ (hl a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
