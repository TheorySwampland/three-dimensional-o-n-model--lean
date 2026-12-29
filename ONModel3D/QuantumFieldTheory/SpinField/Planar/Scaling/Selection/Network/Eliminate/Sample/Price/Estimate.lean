module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Price.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh

/-! Pass from a one-spin prediction bound to an arbitrary fixed finite template. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Equator.Rigid (axialUnit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {R a₁ b₁ : ℝ}

private theorem word_product (w : Label a₁ b₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Spacing) {r q : ℕ}, 0 < r → 1 ≤ q →
      (∀ i, sites a w.val i ∈ box r) →
      (∀ i, move (sites a w.val i) (box (4 * q)) ⊆ box (r - 1)) →
      ((Finset.univ : Finset (Fin w.val.length)) : Set (Fin w.val.length)).PairwiseDisjoint
        (fun i => move (sites a w.val i) (box (4 * q))) →
      prediction (innerWord hν a r w.val).val r ≤
        C ^ w.val.length * ∏ i, prediction
          (fun σ => (axialUnit hν a).val * (σ 0).val (w.val.label i)) q := by
  obtain ⟨C, hC, hc⟩ := Box.prediction_product
  refine ⟨C, hC, fun a {r q} hr hq hsites hin hd => ?_⟩
  let X (i : Fin w.val.length) : Observable := fun σ => (axialUnit hν a).val * (σ 0).val (w.val.label i)
  have hX (i : Fin w.val.length) : IsBoundedObservable (X i) :=
    (coordinate_bounded 0 (w.val.label i)).smul _
  have hs (i : Fin w.val.length) : DependsOn (X i) (box q : Set Site) := by
    intro σ τ he
    exact congrArg (fun z : Spin 2 => (axialUnit hν a).val * z.val (w.val.label i))
      (he 0 (mem_box_norm.mpr (by simp)))
  have h := hc (Finset.univ : Finset (Fin w.val.length)) (sites a w.val) (fun _ => q)
    hr (fun _ _ => hq) hd (fun i _ => hin i) X (fun i _ => hX i) (fun i _ => hs i)
  have he : (fun σ => ∏ i, X i (shift (sites a w.val i) σ)) =
      spinWord (axialUnit hν) a w.val.label (sites a w.val) := by
    funext σ
    simp only [X, shift, add_zero, spinWord]
  rw [innerWord_apply hν hsites, ← he]
  simpa only [Finset.card_univ, Fintype.card_fin] using h

private theorem one_word (hR : 0 < R) (hb : b₁ < R) (w : Label a₁ b₁)
    (hleg : ∀ θ : ℝ, 0 < θ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a : ℕ → Spacing} {r : ℕ → ℕ}, Vanishing a →
        Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) →
        Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 θ) →
        ∀ᶠ n in atTop, ∀ j : Fin 2,
          prediction (fun σ => (axialUnit hν (a n)).val * (σ 0).val j) (r n) ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a : ℕ → Spacing} {r : ℕ → ℕ}, Vanishing a →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) →
      Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R) →
      ∀ᶠ n in atTop, prediction (innerWord hν (a n) (r n) w.val).val (r n) ≤ B := by
  obtain ⟨θ, hθ, hbox⟩ := word_boxes hR hb w
  obtain ⟨K, hK, hk⟩ := hleg θ hθ
  obtain ⟨C, hC, hc⟩ := word_product hν w
  refine ⟨C ^ w.val.length * K ^ w.val.length,
    mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (pow_nonneg hK _), fun {a r} ha hl hr => ?_⟩
  let q (n : ℕ) := ⌊θ * (a n).val⁻¹⌋₊
  have hq : Tendsto (fun n => (a n).val * (q n : ℝ)) atTop (𝓝 θ) := (floor_radius ha hθ).2
  have hk' := hk (a := a) (r := q) ha hl hq
  have hbox' := hbox (a := a) (r := r) ha hr
  filter_upwards [hbox', inner_sites ha hr hb w, hk'] with n hgeom hn hK'
  rcases hgeom with ⟨hnr, hnq, hin, hd⟩
  refine (hc (a n) (q := q n) hnr hnq hn (fun i => hin i (Finset.mem_univ i)) hd).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hC) _)
  have hp : (∏ i : Fin w.val.length, prediction
      (fun σ => (axialUnit hν (a n)).val * (σ 0).val (w.val.label i)) (q n)) ≤
      ∏ _ : Fin w.val.length, K :=
    Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) fun i _ => hK' (w.val.label i)
  simpa only [Fin.prod_const] using hp

private theorem coefficient_price (a : Spacing) (r : ℕ) (c : Label a₁ b₁ →₀ ℝ) :
    prediction (inner hν a r c).val r ≤
      ∑ w : c.support, |c w.val| * prediction (innerWord hν a r w.val.val).val r := by
  classical
  let F (w : c.support) : Observable := c w.val • (innerWord hν a r w.val.val).val
  have hF (w : c.support) (_ : w ∈ Finset.univ) : IsBoundedObservable (F w) :=
    ((innerWord hν a r w.val.val).property.1).smul _
  have he : (inner hν a r c).val = ∑ w : c.support, F w := by
    funext σ
    rw [inner_apply, Finset.sum_apply]
    rfl
  rw [he]
  refine (Gap.Screen.Flow.prediction_sum hF r).trans_eq ?_
  exact Finset.sum_congr rfl fun w _ => prediction_smul _ _ _

/-- A uniform one-spin bound bounds the sum of predictions for a fixed
finite collection of finitely supported synthesis coefficients. -/
theorem price_of_leg {κ : Type} [Fintype κ] (hR : 0 < R) (hb : b₁ < R)
    (c : κ → Label a₁ b₁ →₀ ℝ)
    (hleg : ∀ θ : ℝ, 0 < θ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a : ℕ → Spacing} {r : ℕ → ℕ}, Vanishing a →
        Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) →
        Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 θ) →
        ∀ᶠ n in atTop, ∀ j : Fin 2,
          prediction (fun σ => (axialUnit hν (a n)).val * (σ 0).val j) (r n) ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {a : ℕ → Spacing} {r : ℕ → ℕ}, Vanishing a →
      Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q) →
      Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R) →
      ∀ᶠ n in atTop, ∑ i, prediction (inner hν (a n) (r n) (c i)).val (r n) ≤ A := by
  choose D hD h using fun i (w : (c i).support) => one_word hν hR hb w.val hleg
  refine ⟨∑ i, ∑ w : (c i).support, |c i w.val| * D i w,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ => mul_nonneg (abs_nonneg _) (hD i w),
    fun {a r} ha hl hr => ?_⟩
  have hh : ∀ᶠ n in atTop, ∀ i, ∀ w : (c i).support,
      prediction (innerWord hν (a n) (r n) w.val.val).val (r n) ≤ D i w :=
    eventually_all.mpr fun i => eventually_all.mpr fun w => h i w ha hl hr
  filter_upwards [hh] with n hn
  exact Finset.sum_le_sum fun i _ => (coefficient_price hν (a n) (r n) (c i)).trans
    (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hn i w) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
