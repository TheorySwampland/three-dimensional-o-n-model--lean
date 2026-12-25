module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Planar

/-! The rule of `Planar` as an integral over the times of one bridge. The reading of the
transverse colours may have any sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Reading act mix measurable_act)
open QuantumFieldTheory.SpinField.Critical.Charge (Transverse)
open Duration.Cut Graph.Bridge
open MvPolynomial (X pderiv)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {q : I → ℝ} {G : (I → Transverse i j) → ℝ}

/-- The mean of `level` times the vacuum. -/
def bulk (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N)
    (G : (I → Transverse i j) → ℝ) (f : Duration.Cut.Poly I) (q : I → ℝ) : ℝ :=
  (vacancy (graph u v J hJ) i j q).toReal * level u v J i j G f q

/-- A function of the radii left after the times `T`, zero if no radius is left. -/
def left {V : Type*} [Zero V] (q : I → ℝ) (F : (I → ℝ) → V) (T : I → ℝ) : V :=
  (below q).indicator (fun T => F (q - T)) T

omit [Fintype I] in
theorem left_pos {T : I → ℝ} (hT : T ∈ below q) (x : I) : 0 < (q - T) x := sub_pos.mpr (hT x)

theorem measurable_left {V : Type*} [Zero V] [MeasurableSpace V] {F : (I → ℝ) → V}
    (hF : Measurable F) (q : I → ℝ) : Measurable (left q F) :=
  (hF.comp (measurable_const.sub measurable_id)).indicator (measurableSet_below q)

theorem measurable_bulk (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (f : Duration.Cut.Poly I) :
    Measurable (bulk u v hJ i j G f) :=
  (measurable_vacancy _ i j).ennreal_toReal.mul (continuous_level hG f).measurable

theorem ofReal_bulk (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hG : Continuous G)
    (h₀ : 0 ≤ G) (f : Duration.Cut.Poly I) :
    ENNReal.ofReal (bulk u v hJ i j G f q) =
      blend (flat I i j) (tilt (graph u v J hJ) G) (Duration.Cut.value (graph u v J hJ) f) q := by
  rw [← level_vacancy h hJ hq hG h₀, bulk, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (vacancy_ne_top h hJ hq), mul_comm]

theorem bulk_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : 0 ≤ q) (hG : Continuous G)
    (h₀ : 0 ≤ G) (f : Duration.Cut.Poly I) : 0 ≤ bulk u v hJ i j G f q :=
  mul_nonneg ENNReal.toReal_nonneg (level_nonneg h hJ hq hG h₀ f)

variable [DecidableEq I]

/-- The times of a bridge between two sites. -/
abbrev link (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (x y : I) : Measure (I → ℝ) :=
  raw (graph u v J hJ) (Pi.single x 1) (Pi.single y 1)

/-- One chain as an integral, for a nonnegative transverse reading. -/
theorem lintegral_link (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (hG : Continuous G) (h₀ : 0 ≤ G) (x y : I) (f : Duration.Cut.Poly I) :
    act (mix (graph u v J hJ) (Pi.single x 1) (Pi.single y 1))
        (blend (flat I i j) (tilt (graph u v J hJ) G)
          (Duration.Cut.value (graph u v J hJ) f)) q =
      ∫⁻ T, ENNReal.ofReal (left q (bulk u v hJ i j G f) T) ∂link u v hJ x y := by
  rw [act_raw _ _ _ (measurable_blend _ (measurable_tilt _ hG) (measurable_value _ f)) hq hQ]
  refine lintegral_congr fun T => ?_
  by_cases hT : T ∈ below q
  · rw [left, indicator_of_mem hT, indicator_of_mem hT, ofReal_bulk h hJ (left_pos hT) hG h₀]
  · rw [left, indicator_of_notMem hT, indicator_of_notMem hT, ENNReal.ofReal_zero]

omit [DecidableEq I] in
theorem left_nonneg (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    (f : Duration.Cut.Poly I) (T : I → ℝ) : 0 ≤ left q (bulk u v hJ i j G f) T :=
  indicator_nonneg (fun _ hT => bulk_nonneg h hJ (fun x => (left_pos hT x).le) hG h₀ f) T

/-- The passage from chains to real integrals. -/
theorem bulk_sum (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (hG : Continuous G) (h₀ : 0 ≤ G) (x : I) (F : Duration.Cut.Poly I) (f : I → Duration.Cut.Poly I)
    (hF : blend (flat I i j) (tilt (graph u v J hJ) G)
        (Duration.Cut.value (graph u v J hJ) F) q =
      ∑ b, act (mix (graph u v J hJ) (Pi.single x 1) (Pi.single b 1))
        (blend (flat I i j) (tilt (graph u v J hJ) G)
          (Duration.Cut.value (graph u v J hJ) (f b))) q) :
    (∀ b, Integrable (left q (bulk u v hJ i j G (f b))) (link u v hJ x b)) ∧
      bulk u v hJ i j G F q = ∑ b, ∫ T, left q (bulk u v hJ i j G (f b)) T ∂link u v hJ x b := by
  simp only [lintegral_link h hJ hq hQ hG h₀] at hF
  rw [← ofReal_bulk h hJ hq hG h₀] at hF
  have hn (b : I) := left_nonneg (u := u) (v := v) (q := q) h hJ hG h₀ (f b)
  have hm (b : I) := measurable_left (measurable_bulk (u := u) (v := v) hJ hG (f b)) q
  have hi (b : I) : Integrable (left q (bulk u v hJ i j G (f b))) (link u v hJ x b) := by
    refine ⟨(hm b).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (hn b))]
    exact ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ b)).trans_eq
      hF.symm).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  simp only [← ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall (hn _))] at hF
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => integral_nonneg (hn b)] at hF
  exact (ENNReal.ofReal_eq_ofReal_iff (bulk_nonneg h hJ (fun x => (hq x).le) hG h₀ F)
    (Finset.sum_nonneg fun b _ => integral_nonneg (hn b))).mp hF

/-- The passage to readings of any sign. -/
theorem bulk_signed (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (x : I) (F : Duration.Cut.Poly I)
    (f : I → Duration.Cut.Poly I)
    (hF : ∀ G : (I → Transverse i j) → ℝ, Continuous G → 0 ≤ G →
      (∀ b, Integrable (left q (bulk u v hJ i j G (f b))) (link u v hJ x b)) ∧
        bulk u v hJ i j G F q = ∑ b, ∫ T, left q (bulk u v hJ i j G (f b)) T ∂link u v hJ x b) :
    (∀ b, Integrable (left q (bulk u v hJ i j G (f b))) (link u v hJ x b)) ∧
      bulk u v hJ i j G F q = ∑ b, ∫ T, left q (bulk u v hJ i j G (f b)) T ∂link u v hJ x b := by
  let A (τ : I → Transverse i j) : ℝ := max (G τ) 0
  let B (τ : I → Transverse i j) : ℝ := max (-G τ) 0
  have hA : Continuous A := hG.max continuous_const
  have hB : Continuous B := hG.neg.max continuous_const
  have he : G = fun τ => A τ - B τ := funext fun τ => by
    rcases le_total (G τ) 0 with h | h
    · simp [A, B, h]
    · simp [A, B, h]
  obtain ⟨a₁, a₂⟩ := hF A hA fun _ => le_max_right _ _
  obtain ⟨b₁, b₂⟩ := hF B hB fun _ => le_max_right _ _
  have hd (F : Duration.Cut.Poly I) (r : I → ℝ) : bulk u v hJ i j G F r =
      bulk u v hJ i j A F r - bulk u v hJ i j B F r := by
    rw [bulk, bulk, bulk, ← mul_sub, ← level_sub hA hB, ← he]
  have hl (b : I) : left q (bulk u v hJ i j G (f b)) =
      fun T => left q (bulk u v hJ i j A (f b)) T - left q (bulk u v hJ i j B (f b)) T := by
    funext T
    by_cases hT : T ∈ below q
    · simp only [left, indicator_of_mem hT, hd]
    · simp only [left, indicator_of_notMem hT, sub_zero]
  refine ⟨fun b => (hl b) ▸ (a₁ b).sub (b₁ b), ?_⟩
  rw [hd, a₂, b₂, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [hl b, integral_sub (a₁ b) (b₁ b)]

/-- A positive label of the plane. -/
theorem join_left (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (hG : Continuous G) (x : I) (f : Duration.Cut.Poly I) :
    (∀ b, Integrable (left q (bulk u v hJ i j G (pderiv (Sum.inr b) f))) (link u v hJ x b)) ∧
      bulk u v hJ i j G (X (Sum.inl x) * f) q =
        ∑ b, ∫ T, left q (bulk u v hJ i j G (pderiv (Sum.inr b) f)) T ∂link u v hJ x b :=
  bulk_signed hJ hG x _ _ fun _ hG h₀ =>
    bulk_sum h hJ hq hQ hG h₀ x _ _ (blend_left _ hG q x f)

/-- A negative label of the plane. -/
theorem join_right (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1)
    (hG : Continuous G) (x : I) (f : Duration.Cut.Poly I) :
    (∀ b, Integrable (left q (bulk u v hJ i j G (pderiv (Sum.inl b) f))) (link u v hJ x b)) ∧
      bulk u v hJ i j G (X (Sum.inr x) * f) q =
        ∑ b, ∫ T, left q (bulk u v hJ i j G (pderiv (Sum.inl b) f)) T ∂link u v hJ x b :=
  bulk_signed hJ hG x _ _ fun _ hG h₀ =>
    bulk_sum h hJ hq hQ hG h₀ x _ _ (blend_right _ hG q x f)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
