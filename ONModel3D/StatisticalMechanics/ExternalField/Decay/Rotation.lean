module

public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Domination
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Current
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Source

/-! Site-dependent rotation in the plane of the field and the free component.
The one-site terms contribute the field minus the slope of the penalty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay

open MeasureTheory LeeYang
open PhaseDiagram.Length (pole_apply inner_pole)
open LayerBridge.Capacity (Changes turn current exchange generator changes_exchange
  continuous_current hasDerivAt_turn_coord variation)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a e : Fin N}
  {u v : E → I} {J : E → ℝ} {w A : I → Fin N → ℝ} {f : I → ℝ}

theorem generator_apply (hae : a ≠ e) (x : SpinSpace N) (k : Fin N) :
    (generator a e).op x k = if k = e then x a else if k = a then -x e else 0 := by
  by_cases hk : k = e
  · subst hk
    simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, inner_pole, pole_apply, hae.symm]
  · by_cases hl : k = a
    · subst hl
      simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, inner_pole, pole_apply, hk]
    · simp [generator, PhaseDiagram.Infrared.planeGenerator_apply, inner_pole, pole_apply, hk, hl]

/-- The weighted readings created by the one-site terms. -/
def torque (a e : Fin N) (w A : I → Fin N → ℝ) (f : I → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ i, f i * ((w i e - 2 * A i e * (σ i).val e) * (σ i).val a)

omit [Fintype I] in
theorem hasDerivAt_site (hae : a ≠ e) (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0) (t : ℝ)
    (σ : I → Spin N) (i : I) (k : Fin N) :
    HasDerivAt (fun z => w i k * (turn a e f z σ i).val k - A i k * ((turn a e f z σ i).val k)^2)
      (if k = e then f i * ((w i e - 2 * A i e * (turn a e f t σ i).val e) *
        (turn a e f t σ i).val a) else 0) t := by
  have h := hasDerivAt_turn_coord a e k f t σ i
  refine ((h.const_mul (w i k)).fun_sub ((h.fun_pow 2).const_mul (A i k))).congr_deriv ?_
  rw [generator_apply hae]
  by_cases hk : k = e
  · subst hk
    simp only [ite_true]
    ring
  · by_cases hl : k = a
    · subst hl
      simp [hw, ha, hk]
    · simp [hk, hl]

theorem changes_graphAction (hae : a ≠ e) (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0) :
    Changes a e f (graphAction u v J w A)
      (fun σ => -current u v J a e f σ + torque a e w A f σ) := by
  intro t σ
  refine (changes_exchange u v J a e f t σ).fun_add ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      hasDerivAt_site (f := f) hae hw ha t σ i k
  refine h.congr_deriv ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, torque]

theorem continuous_torque : Continuous (torque (I := I) a e w A f) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_const.sub (continuous_const.mul (continuous_coord i e))).mul (continuous_coord i a))

/-- The local Ward identity at the site `m`. -/
theorem ward (hae : a ≠ e) (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0) (m : I) :
    f m * mean (graphAction u v J w A) (fun σ => (σ m).val e) =
      mean (graphAction u v J w A)
        (fun σ => (σ m).val a * (-current u v J a e f σ + torque a e w A f σ)) := by
  have hc : Changes a e f (fun σ => (σ m).val a) (fun σ => -(f m * (σ m).val e)) := by
    intro t σ
    refine (hasDerivAt_turn_coord a e a f t σ m).congr_deriv ?_
    rw [generator_apply hae, ite_eq_right hae, ite_eq_left rfl, mul_neg]
  have h := variation (D := fun σ => -current u v J a e f σ + torque a e w A f σ)
    (G := fun σ => -(f m * (σ m).val e)) (continuous_graphAction u v J w A)
    ((continuous_current u v J a e f).neg.add continuous_torque) (continuous_coord m a)
    (continuous_const.mul (continuous_coord m e)).neg (changes_graphAction hae hw ha) hc
  rw [LayerBridge.Capacity.mean_neg, neg_inj, LayerBridge.Capacity.mean_const_mul] at h
  exact h

omit [Fintype I] in
theorem current_eq (hae : a ≠ e) (σ : I → Spin N) : current u v J a e f σ =
    ∑ b, J b * (f (u b) - f (v b)) *
      ((σ (u b)).val e * (σ (v b)).val a - (σ (v b)).val e * (σ (u b)).val a) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hi (x y : SpinSpace N) : ⟪x, y⟫_ℝ = ∑ k, x k * y k := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hi, Finset.sum_eq_add_of_mem e a (Finset.mem_univ _) (Finset.mem_univ _) hae.symm]
  · rw [generator_apply hae, generator_apply hae, ite_eq_left rfl, ite_eq_right hae,
      ite_eq_left rfl]
    ring
  · intro k _ hk
    rw [generator_apply hae, ite_eq_right hk.1, ite_eq_right hk.2, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay
end
