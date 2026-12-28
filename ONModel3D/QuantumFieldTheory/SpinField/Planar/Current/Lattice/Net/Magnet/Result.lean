module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Magnet.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Magnet.Function
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Single

/-!
# A finite list of magnets for one cube

Seen from outside the double cube, a bounded function of the spins of a
cube is a smoothed function of finitely many bounded windows. The windows
are replaced by fixed tests and the function by one of a finite list. The
list does not depend on the spacing or on the function of the spins.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTInfra.Lattice.MaximalCorrelation renaming translate → slide
open Current.Lattice.Layer (mesh mesh_pos)
open Current.Lattice.Identify (sampled)
open Current.Lattice.Unique (Within)
open Stress Stress.Fixed Stress.Fixed.Gap
open Report (smooth_test continuous_smooth)
open Recovery.Prediction (compare cost)
open Stress.Fixed.Construction.Displacement.Report (Window wall SingleBox)
open Scaling.Collision (cell)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ R ε : ℝ} {a : ℕ → Spacing}


/-- Three comparisons add up in square mean. -/
theorem square_chain {x y u w d : ℝ} (hy : |y| ≤ 1) (hu : |u| ≤ 1) (hw : |u - w| ^ 2 ≤ d) :
    |x - w| ^ 2 ≤ 3 * |x - y| ^ 2 + 6 * |y - u| + 3 * d := by
  have h₁ : |y - u| ≤ 2 := (abs_sub y u).trans (by linarith only [hy, hu])
  have h₂ : |y - u| ^ 2 ≤ 2 * |y - u| := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
  rw [sq_abs] at h₂ hw ⊢
  rw [sq_abs]
  nlinarith only [h₂, hw, sq_nonneg ((x - y) - (y - u)), sq_nonneg ((y - u) - (u - w)),
    sq_nonneg ((x - y) - (u - w))]

/-- A finite list of magnets replaces every bounded function of the spins of one cube. -/
theorem exists_magnets (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : SingleBox ν) (ha : Vanishing a)
    (c : Point 2) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (L : ℕ) (b : Fin L → Block) (q : ∀ j, (Fin (b j).n → ℝ) → ℝ),
      (∀ j, Within {y | ‖y - c‖ < 4 * R} (b j)) ∧ (∀ j, Continuous (q j) ∧ ∀ x, |q j x| ≤ 1) ∧
      ∀ᶠ k in atTop, ∀ n : ℕ, R ≤ (a k).val * n → (a k).val * n ≤ R + 3 * (a k).val →
        ∀ X : Observable, Measurable X → DependsOn X (box n : Set Site) → (∀ σ, |X σ| ≤ 1) →
          ∃ j, (∫ σ, |wall (2 * n) X (slide (cell (a k) c) σ) -
            q j (fun i => sampled z S (a k) σ ((b j).tests i))| ^ 2 ∂ν.toMeasure) ≤ ε ^ 2 := by
  classical
  obtain ⟨m, C, noise, hC, hn, hbox⟩ := hs (ε / 3) (by positivity)
  obtain ⟨e, he, hcmp⟩ := compare hn m (by positivity : 0 < ε ^ 2 / 24)
  obtain ⟨B, hB, hscale⟩ := scale_bound hν hS h ha hR
  let s : Spacing := ⟨15 / 4 * R, mul_pos (by norm_num) hR⟩
  have hsv : s.val = 15 / 4 * R := rfl
  obtain ⟨I, hI, hnet⟩ := net_at hν hS h ha c s (mul_pos hC hB) (half_pos he)
  obtain ⟨B₁, hB₁, hsmall⟩ := small_reading hν hS h (‖c‖ + 4 * R)
  have hsup : ∃ G : ℝ, 0 < G ∧ ∀ f ∈ I, ∀ y, ‖f y‖ ≤ G := by
    choose g hg using fun f : I => (hI f.val f.property).1.exists_bound_of_continuous f.val.continuous
    refine ⟨1 + ∑ f, |g f|, by positivity, fun f hf y => (hg ⟨f, hf⟩ y).trans ?_⟩
    have h₁ := Finset.single_le_sum (f := fun f => |g f|) (fun f _ => abs_nonneg _)
      (Finset.mem_univ (⟨f, hf⟩ : I))
    linarith only [h₁, le_abs_self (g ⟨f, hf⟩)]
  obtain ⟨G, hG, hsup⟩ := hsup
  let ρ := 96 * ((m : ℝ) + 1) * (B₁ * G) / ε ^ 2
  have hρ : 0 < ρ := by positivity
  obtain ⟨P, hP, hPn⟩ := smooth_net hn m ρ (by positivity : 0 < ε / 4)
  let J := (Fin m → I) × P
  let E : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => bundle fun i => ((E j).1 i).val,
    fun j x => Report.smooth noise (E j).2.val fun i => ∑ c' : Fin 2, x (finProdFinEquiv (i, c')),
    fun j k => ?_, fun j => ⟨?_, fun x => (smooth_test noise (hP _ (E j).2.property)).2 _⟩, ?_⟩
  · have h₁ := hI _ ((E j).1 (finProdFinEquiv.symm k).1).property
    have h₂ := split_support h₁.1 (finProdFinEquiv.symm k).2
    refine ⟨h₂.1, h₂.2.trans (h₁.2.trans fun y hy => ?_)⟩
    have h₃ : ‖y - c‖ < 15 / 4 * R := hy
    change ‖y - c‖ < 4 * R
    linarith only [h₃, hR]
  · exact (continuous_smooth hn (hP _ (E j).2.property)).comp
      (continuous_pi fun i => continuous_finsetSum _ fun c' _ => continuous_apply _)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hbox
  have ha₀ : Tendsto (fun k => (a k).val) atTop (𝓝 0) := ha
  have hlarge : ∀ᶠ k in atTop, (a k).val * r₀ < R := by
    have h₁ := ha₀.mul_const (r₀ : ℝ)
    rw [zero_mul] at h₁
    exact h₁.eventually_lt_const hR
  filter_upwards [hlarge, ha₀.eventually_le_const (by positivity : 0 < R / 50), hscale, hnet,
    (Ratio.tendsto_atBot_of_vanishing ha).eventually hsmall] with k h₁ h₂ hscale hnet hsmall
    n hn₁ hn₂ X hX hXd hXb
  have hak : 0 < (a k).val := (a k).property
  have hnr : r₀ ≤ n := by
    by_contra hlt
    have h₃ : (n : ℝ) ≤ r₀ := Nat.cast_le.mpr (not_le.mp hlt).le
    linarith only [h₁, hn₁, mul_le_mul_of_nonneg_left h₃ hak.le]
  obtain ⟨w, q, hq, hd⟩ := hr₀ n hnr X hX hXd hXb
  choose f hf hf' using fun i => hnet (box (3 * n)) (fun x hx => by
    have h₃ := mul_le_mul_of_nonneg_left (mem_box_norm.mp hx) hak.le
    push_cast at h₃
    rw [hsv]
    linarith only [h₃, hn₂, h₂, hR]) (w.weight i) (fun x _ => by
    refine (w.bound i x).trans ?_
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hscale n hn₁) hC.le) (w.color i)
  let U (σ : SpinConfiguration 2) (i : Fin m) : ℝ :=
    ∑ x ∈ box (3 * n), w.weight i x * (σ (cell (a k) c + x)).val (w.color i)
  let Y (σ : SpinConfiguration 2) (i : Fin m) : ℝ := sampled z S (a k) σ (f i)
  have hval (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val := by
    have h₃ : Continuous fun σ : SpinConfiguration 2 => σ x := continuous_apply x
    exact continuous_subtypeVal.comp h₃
  have hspin (i : Fin 2) (x : Site) : Continuous fun σ : SpinConfiguration 2 => (σ x).val i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hval x)
  have hU : Continuous U := continuous_pi fun i => continuous_finsetSum _ fun x _ =>
    continuous_const.mul (hspin _ _)
  have hY : Continuous Y := continuous_pi fun i =>
    (continuous_eval_const (f i)).comp ((lattice_scaled hS z).continuous _)
  have hint {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hUi (i) : Continuous fun σ => U σ i := (continuous_apply i).comp hU
  have hYi (i) : Continuous fun σ => Y σ i := (continuous_apply i).comp hY
  have hnear := hcmp ν.toMeasure hU.measurable hY.measurable (fun i => by
    refine lt_of_le_of_lt ((integral_mono (Recovery.Prediction.integrable_cost _ (hUi i).measurable
      (hYi i).measurable) (hint ((hUi i).sub (hYi i)).abs) fun σ => min_le_right _ _).trans
      (hf' i)) (half_lt_self he)) q hq
  obtain ⟨p, hp, hpq⟩ := hPn q hq
  obtain ⟨j, hj⟩ := E.surjective (fun i => ⟨f i, hf i⟩, ⟨p, hp⟩)
  refine ⟨j, ?_⟩
  have hread (σ) : Report.smooth noise (E j).2.val (fun i => ∑ c' : Fin 2,
      sampled z S (a k) σ ((bundle fun i => ((E j).1 i).val).tests (finProdFinEquiv (i, c')))) =
      Report.smooth noise p (Y σ) := by
    simp_rw [bundle_sum]
    rw [hj]
  have hsq := continuous_smooth hn hq
  have hsp := continuous_smooth hn (hP p hp)
  let A : Observable := wall (2 * n) X
  have hA : Stress.Fixed.IsBoundedObservable A :=
    (show Stress.Fixed.IsBoundedObservable X from ⟨hX, 1, hXb⟩).gibbsAverage _
  have hAb (σ) : |A σ| ≤ 1 := Construction.Displacement.Report.estimate _ hXb σ
  let V : Observable := w.value noise q
  have hVc : Continuous V := hsq.comp (continuous_pi fun i => continuous_finsetSum _ fun x _ =>
    continuous_const.mul (hspin _ _))
  have hVb (σ) : |V σ| ≤ 1 := (smooth_test noise hq).2 _
  let T : SpinConfiguration 2 → SpinConfiguration 2 := slide (cell (a k) c)
  have hT : Measurable T := measurable_pi_iff.mpr fun x => measurable_pi_apply _
  have hD : Measurable fun σ => |A σ - V σ| ^ 2 := (hA.1.sub hVc.measurable).norm.pow_const 2
  have i₁ : Integrable (fun σ => |A (T σ) - Report.smooth noise q (U σ)| ^ 2) ν.toMeasure := by
    refine Integrable.of_bound (hD.comp hT).aestronglyMeasurable 4 (.of_forall fun σ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h₃ : |A (T σ) - V (T σ)| ≤ 2 := (abs_sub _ _).trans (by linarith only [hAb (T σ), hVb (T σ)])
    exact (pow_le_pow_left₀ (abs_nonneg _) h₃ 2).trans_eq (by norm_num)
  have h₃ : ∫ σ, |A (T σ) - Report.smooth noise q (U σ)| ^ 2 ∂ν.toMeasure ≤ (ε / 3) ^ 2 :=
    (Stress.Fixed.integral_translate hν (cell (a k) c) hD).trans_le hd
  have i₂ : Integrable (fun σ => |Report.smooth noise q (U σ) - Report.smooth noise q (Y σ)|)
      ν.toMeasure := hint ((hsq.comp hU).sub (hsq.comp hY)).abs
  have i₃ : Integrable (fun σ => ∑ i, |Y σ i|) ν.toMeasure :=
    hint (continuous_finsetSum _ fun i _ => (hYi i).abs)
  have h₄ : ∫ σ, ∑ i, |Y σ i| ∂ν.toMeasure ≤ m * (B₁ * G) := by
    rw [integral_finsetSum _ fun i _ => hint (hYi i).abs]
    refine (Finset.sum_le_card_nsmul _ _ (B₁ * G) fun i _ => ?_).trans_eq (by
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine hsmall (f i) G hG (hsup _ (hf i)) fun y hy => ?_
    have h₅ : ‖y - c‖ < 15 / 4 * R := (hI _ (hf i)).2 (subset_tsupport _ hy)
    have h₆ := norm_add_le (y - c) c
    rw [sub_add_cancel] at h₆
    linarith only [h₅, h₆, hR]
  have htail (σ) : |Report.smooth noise q (Y σ) - Report.smooth noise p (Y σ)| ^ 2 ≤
      (ε / 4) ^ 2 + 4 / ρ * ∑ i, |Y σ i| := by
    have hsum : 0 ≤ ∑ i, |Y σ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    by_cases hv : ‖Y σ‖ ≤ ρ
    · refine (pow_le_pow_left₀ (abs_nonneg _) (hpq (Y σ) hv) 2).trans ?_
      exact le_add_of_nonneg_right (by positivity)
    · have h₅ : ρ ≤ ∑ i, |Y σ i| := by
        refine (not_le.mp hv).le.trans ((pi_norm_le_iff_of_nonneg hsum).mpr fun i => ?_)
        exact Finset.single_le_sum (f := fun i => |Y σ i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)
      have h₆ : 4 ≤ 4 / ρ * ∑ i, |Y σ i| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
        exact mul_le_mul_of_nonneg_left h₅ (by norm_num)
      have h₇ : |Report.smooth noise q (Y σ) - Report.smooth noise p (Y σ)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith only [(smooth_test noise hq).2 (Y σ),
          (smooth_test noise (hP p hp)).2 (Y σ)])
      have h₈ := pow_le_pow_left₀ (abs_nonneg _) h₇ 2
      linarith only [h₆, h₈, sq_nonneg (ε / 4)]
  have hpoint (σ) : |A (T σ) - Report.smooth noise p (Y σ)| ^ 2 ≤
      3 * |A (T σ) - Report.smooth noise q (U σ)| ^ 2 +
        6 * |Report.smooth noise q (U σ) - Report.smooth noise q (Y σ)| +
        (3 * (ε / 4) ^ 2 + 12 / ρ * ∑ i, |Y σ i|) := by
    refine (square_chain ((smooth_test noise hq).2 (U σ)) ((smooth_test noise hq).2 (Y σ))
      (htail σ)).trans_eq ?_
    ring
  calc
    _ = ∫ σ, |A (T σ) - Report.smooth noise p (Y σ)| ^ 2 ∂ν.toMeasure :=
      integral_congr_ae (.of_forall fun σ => congrArg (fun x => |A (T σ) - x| ^ 2) (hread σ))
    _ ≤ ∫ σ, (3 * |A (T σ) - Report.smooth noise q (U σ)| ^ 2 +
        6 * |Report.smooth noise q (U σ) - Report.smooth noise q (Y σ)| +
        (3 * (ε / 4) ^ 2 + 12 / ρ * ∑ i, |Y σ i|)) ∂ν.toMeasure :=
      integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _)
        (((i₁.const_mul 3).add (i₂.const_mul 6)).add ((integrable_const _).add (i₃.const_mul _)))
        (.of_forall hpoint)
    _ = 3 * ∫ σ, |A (T σ) - Report.smooth noise q (U σ)| ^ 2 ∂ν.toMeasure +
        6 * ∫ σ, |Report.smooth noise q (U σ) - Report.smooth noise q (Y σ)| ∂ν.toMeasure +
        (3 * (ε / 4) ^ 2 + 12 / ρ * ∫ σ, ∑ i, |Y σ i| ∂ν.toMeasure) := by
      rw [integral_add ((i₁.const_mul 3).fun_add (i₂.const_mul 6))
        ((integrable_const _).fun_add (i₃.const_mul _)), integral_add (i₁.const_mul 3) (i₂.const_mul 6),
        integral_add (integrable_const _) (i₃.const_mul _), integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 3 * (ε / 3) ^ 2 + 6 * (ε ^ 2 / 24) + (3 * (ε / 4) ^ 2 + 12 / ρ * (m * (B₁ * G))) := by
      gcongr
    _ ≤ ε ^ 2 := by
      have h₅ : 12 / ρ * (m * (B₁ * G)) ≤ ε ^ 2 / 8 := by
        have h₆ : 12 / ρ * (((m : ℝ) + 1) * (B₁ * G)) = ε ^ 2 / 8 := by
          simp only [ρ]
          field_simp
          norm_num
        rw [← h₆]
        gcongr
        linarith only
      nlinarith only [h₅, sq_nonneg ε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
