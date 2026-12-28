module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Approximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform second moments and convergence on a finite window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {X : Type} [MeasureSpace X] {L : Set X} {F G : Spacing → X → ℝ}

/-- The integration window is independent of the mesh. -/
def Square (L : Set X) (F : Spacing → X → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in (atBot : Filter Spacing), IntegrableOn (F t) L ∧
    IntegrableOn (fun x => F t x ^ 2) L ∧ (∫ x in L, F t x ^ 2) ≤ C

theorem Square.mul (hF : Square L F) (c : ℝ) :
    Square L fun t x => c * F t x := by
  obtain ⟨C, hC, hc⟩ := hF
  refine ⟨c^2*C, by positivity, ?_⟩
  filter_upwards [hc] with t ht
  simp only [mul_pow, integral_const_mul]
  exact ⟨ht.1.const_mul _, ht.2.1.const_mul _, mul_le_mul_of_nonneg_left ht.2.2 (sq_nonneg _)⟩

theorem Square.add (hF : Square L F) (hG : Square L G) :
    Square L fun t x => F t x + G t x := by
  obtain ⟨C, hC, hc⟩ := hF
  obtain ⟨D, hD, hd⟩ := hG
  refine ⟨2*(C+D), by positivity, ?_⟩
  filter_upwards [hc,hd] with t ht hu
  have hi := (ht.2.1.add hu.2.1).const_mul 2
  have hh (x) : (F t x + G t x)^2 ≤ 2 * (F t x^2 + G t x^2) := by
    linarith only [sq_nonneg (F t x - G t x)]
  have hm := ht.1.add hu.1
  have hs : IntegrableOn (fun x => (F t x + G t x)^2) L := by
    refine hi.mono' ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).comp_aestronglyMeasurable hm.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh x
  refine ⟨hm, hs, (integral_mono hs hi hh).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add ht.2.1 hu.2.1]
  exact mul_le_mul_of_nonneg_left (add_le_add ht.2.2 hu.2.2) zero_le_two

theorem Square.sum {I : Type} [Fintype I] {U : I → Spacing → X → ℝ}
    (h : ∀ i, Square L (U i)) : Square L fun t x => ∑ i, U i t x := by
  classical
  suffices ∀ s : Finset I, Square L fun t x => ∑ i ∈ s, U i t x from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, .of_forall fun _ => ?_⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem clip (x : ℝ) {M : ℝ} (hM : 0 < M) : |x| ≤ min M |x| + x^2 / M := by
  rcases le_total M |x| with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_of_le hM.le ((le_div_iff₀ hM).mpr
      (by nlinarith only [sq_abs x, mul_le_mul_of_nonneg_left h (abs_nonneg x)]))
  · rw [min_eq_right h]
    exact le_add_of_nonneg_right (by positivity)

theorem Square.small (h : Square L F) (hL : volume L ≠ ⊤)
    (hz : ∀ᵐ x ∂volume.restrict L, Tendsto (fun t => F t x) atBot (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atBot, (∫ x in L, |F t x|) < ε := by
  obtain ⟨C, hC, hc⟩ := h
  intro ε hε
  let M := (C+1)/(ε/2)
  have hM : 0 < M := by unfold M; positivity
  have hsmall : C / M < ε/2 := by
    rw [div_lt_iff₀ hM, show M = (C+1)/(ε/2) from rfl,
      mul_div_cancel₀ _ (half_pos hε).ne']
    linarith
  let G := fun t x => min M |F t x|
  have hg : ∀ᶠ t in atBot, AEStronglyMeasurable (G t) (volume.restrict L) :=
    hc.mono fun t ht => (show Continuous fun y : ℝ => min M |y| by fun_prop).comp_aestronglyMeasurable ht.1.aestronglyMeasurable
  have hlim : Tendsto (fun t => ∫ x in L, G t x) atBot (𝓝 0) := by
    conv_rhs => rw [show (0:ℝ) = ∫ _ : X in L, (0:ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) hg
      (.of_forall fun t => ae_of_all _ fun x => ?_) (integrableOn_const hL) ?_
    · rw [Real.norm_of_nonneg (show 0 ≤ G t x from le_min hM.le (abs_nonneg _))]
      exact min_le_left _ _
    · filter_upwards [hz] with x hx
      simpa only [abs_zero, min_eq_right hM.le] using
        (tendsto_const_nhds (x := M)).min hx.abs
  filter_upwards [hc, hg, hlim.eventually_lt_const (half_pos hε)] with t ht hm hu
  have hi : IntegrableOn (G t) L := by
    refine ht.1.abs.mono' hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ G t x from le_min hM.le (abs_nonneg _))]
    exact min_le_right _ _
  refine (integral_mono ht.1.abs (hi.add (ht.2.1.div_const M))
    (fun x => clip (F t x) hM)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (ht.2.1.div_const M), integral_div]
  linarith only [hu, hsmall, div_le_div_of_nonneg_right ht.2.2 hM.le]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
