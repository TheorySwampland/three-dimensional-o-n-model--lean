module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Peel

/-! The circle formula, insert/sample.md (2) in rooted form, and the open bridge between
two labels of one colour, for the measure of the times of one bridge. A circle through a
mark is a bridge from its site to itself. The other marks are read either by the times of
the bridge or by the model with the radii left, to which the formula applies again. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open scoped ENNReal
open Graph.Bridge
open MvPolynomial (X C)

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq ι] {N : ℕ+}
  {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ}

/-- The times of one bridge from `y` to `z` with the vacuum divided out. -/
def path (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (y z : I) :
    Measure (I → ℝ) := (link u v hJ y z).withDensity (density (graph u v J hJ) i j)

/-- This is the measure of `Graph.Bridge.Result` for one bridge. -/
theorem path_eq (hJ : ∀ e, 0 ≤ J e) (y z : I) : path u v hJ i j y z =
    (Result.times u v hJ i j (fun _ : Fin 1 => Pi.single y 1) fun _ => Pi.single z 1).map
      fun T => T 0 := by
  refine Measure.ext_of_lintegral _ fun A hA => ?_
  have h0 : Measurable fun T : Fin 1 → I → ℝ => T 0 := measurable_pi_apply 0
  have hd := measurable_density (graph u v J hJ) i j
  rw [lintegral_map hA h0, path, lintegral_withDensity_eq_lintegral_mul _ hd hA]
  change _ = ∫⁻ T, A (T 0) ∂bridges (graph u v J hJ) i j _ _
  rw [lintegral_bridges _ _ _ (A := fun T : Fin 1 → I → ℝ => A (T 0)) (hA.comp h0),
    lintegral_free _ _ _ (A := fun T : Fin 1 → I → ℝ =>
      density (graph u v J hJ) i j (total T) * A (T 0))
      ((hd.comp (measurable_total 1)).mul (hA.comp h0))]
  refine lintegral_congr fun t => ?_
  have hT (T : Fin 0 → I → ℝ) : total (Fin.cons t T : Fin 1 → I → ℝ) = t := by
    rw [total_cons]
    simp [total]
  simp only [hT, Fin.cons_zero, lintegral_const]
  rw [free, Measure.pi_of_empty]
  simp

omit [DecidableEq ι] in
/-- The remaining mean over the times of a bridge, with the vacuum divided out. -/
theorem worn_path (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (B : Finset ι) (y z : I)
    (F : Field I N) : ∫ T, rest u v hJ i j F 1 T ∂worn u v hJ x B y z =
      ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) *
        ∫ T, (∏ k ∈ B, (T (x k) : ℂ)) * mom u v J F (1 - T) ∂path u v hJ i j y z := by
  have hp : ∀ x : I, (0 : ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  have hz : (vacancy (graph u v J hJ) i j 1).toReal ≠ 0 :=
    (ENNReal.toReal_pos (vacancy_ne_zero h hJ hp) (vacancy_ne_top h hJ hp)).ne'
  have hd := measurable_density (graph u v J hJ) i j
  rw [worn, integral_withDensity_eq_integral_toReal_smul (measurable_spents x B)
      (.of_forall fun T => ENNReal.prod_lt_top fun k _ => ENNReal.ofReal_lt_top), path,
    integral_withDensity_eq_integral_toReal_smul hd ?_, ← integral_const_mul]
  · refine integral_congr_ae ?_
    filter_upwards [link_nonneg (u := u) (v := v) hJ y z] with T hT
    have hs : (∏ k ∈ B, spent x k T).toReal = ∏ k ∈ B, T (x k) := by
      rw [ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun k _ => ENNReal.toReal_ofReal (hT (x k))
    simp only [hs, Complex.real_smul]
    by_cases hb : T ∈ below 1
    · rw [rest, left, indicator_of_mem hb, density, indicator_of_mem hb, ENNReal.toReal_div, full]
      push_cast
      have hz' : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      field_simp
    · rw [rest, left, indicator_of_notMem hb, density, indicator_of_notMem hb]
      simp
  · refine .of_forall fun T => ?_
    by_cases hb : T ∈ below 1
    · rw [density, indicator_of_mem hb]
      exact ENNReal.div_lt_top (vacancy_ne_top h hJ (left_pos hb)) (vacancy_ne_zero h hJ hp)
    · rw [density, indicator_of_notMem hb]
      exact ENNReal.zero_lt_top

omit [DecidableEq I] in
/-- At the squared radius one the mean is the one of the model. -/
theorem mom_one (u v : E → I) (J : E → ℝ) (F : Field I N) : mom u v J F 1 =
    Graph.Source.average u v J fun σ =>
      MvPolynomial.eval (fun p : I × Fin N => ((σ p.1).val p.2 : ℂ)) F := by
  have h (σ : I → Spin N) : spot 1 σ = fun p : I × Fin N => ((σ p.1).val p.2 : ℂ) := by
    funext p
    simp [spot]
  simp only [mom, dim_one, h]

/-- The open bridge between two labels of the colour `a` in the presence of marks. -/
theorem open_bridge (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (χ : ι → Fin N → ℂ) (x : ι → I) (a : Fin N)
    (S : Finset ι) (y z : I) :
    mom u v J (X (y, a) * (X (z, a) * marks χ x S)) 1 =
      ∑ B ∈ S.powerset, 1 / 2 * (∏ k ∈ B, χ k a) * ∫ T, (∏ k ∈ B, (T (x k) : ℂ)) *
        mom u v J (marks χ x (S \ B)) (1 - T) ∂path u v hJ i j y z := by
  have hp : ∀ x : I, (0 : ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  have hz : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (vacancy_ne_zero h hJ hp) (vacancy_ne_top h hJ hp)).ne'
  have hc := chain_marks (u := u) (v := v) h hJ χ x a S hp le_rfl y z
  simp only [worn_path h hJ] at hc
  rw [full] at hc
  refine mul_left_cancel₀ hz (hc.trans ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

/-- The circle through the mark `χ₀` at `y`, at all squared radii. -/
theorem circle_full (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (χ₀ : Fin N → ℂ) (χ : ι → Fin N → ℂ)
    (x : ι → I) (S : Finset ι) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) (y : I) :
    full u v hJ i j (mark χ₀ y * marks χ x S) q =
      ∑ B ∈ S.powerset, (1 / 2 * ∑ a, χ₀ a * ∏ k ∈ B, χ k a) *
        ∫ T, rest u v hJ i j (marks χ x (S \ B)) q T ∂worn u v hJ x B y y := by
  have he : mark χ₀ y * marks χ x S =
      ∑ a, C (χ₀ a) * (X (y, a) * (X (y, a) * marks χ x S)) := by
    rw [mark, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [he, full_sum, full_smul, chain_marks h hJ χ x _ S hq hQ y y, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun a _ => by ring

/-- The circle formula. The circle through the first mark is a bridge from its site to
itself; it contains the marks `B` and leaves the others to the remaining radii. -/
theorem circle (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (χ₀ : Fin N → ℂ) (χ : ι → Fin N → ℂ)
    (x : ι → I) (S : Finset ι) (y : I) :
    mom u v J (mark χ₀ y * marks χ x S) 1 =
      ∑ B ∈ S.powerset, (1 / 2 * ∑ a, χ₀ a * ∏ k ∈ B, χ k a) * ∫ T, (∏ k ∈ B, (T (x k) : ℂ)) *
        mom u v J (marks χ x (S \ B)) (1 - T) ∂path u v hJ i j y y := by
  have hp : ∀ x : I, (0 : ℝ) < (1 : I → ℝ) x := fun _ => one_pos
  have hz : ((vacancy (graph u v J hJ) i j 1).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (vacancy_ne_zero h hJ hp) (vacancy_ne_top h hJ hp)).ne'
  have hc := circle_full (u := u) (v := v) h hJ χ₀ χ x S hp le_rfl y
  simp only [worn_path h hJ] at hc
  rw [full] at hc
  refine mul_left_cancel₀ hz (hc.trans ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
