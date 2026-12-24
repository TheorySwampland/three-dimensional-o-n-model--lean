module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Concave
public import ONModel3D.StatisticalMechanics.LeeYang.Admits
public import ONModel3D.StatisticalMechanics.LeeYang.Bond
import Mathlib.Tactic.Ring

/-! Stable approximants which keep the charge symmetry of one plane, for the
exchange energy of a finite graph. Their limits give the sign of the second
logarithmic derivative in every real combination of equal charges,
longitudinal-zero/balance.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MvPolynomial LeeYang Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {I : Type*} [Fintype I] {N : ℕ+} {a j : Fin N} {U : (I → Spin N) → ℝ}

/-- The potential `U` has approximants which are stable along `a`, invariant
in the plane of `a` and `j`, and converge for every real linear source. -/
def Charged (a j : Fin N) (U : (I → Spin N) → ℝ) : Prop :=
  Continuous U ∧ ∃ (P : ℕ → MvPolynomial (Axis I N) ℝ) (r : ℝ),
    Stable a P ∧ (∀ m, Invariant a j (P m)) ∧
      ∀ x : Axis I N → ℝ, x none = 1 → ∃ M : ℝ,
        Reads a x P (fun σ => (Real.exp (U σ + r) : ℂ) * Complex.exp (signal a x σ)) M

theorem charged_zero (I : Type*) [Fintype I] (haj : a ≠ j) :
    Charged (I := I) a j (fun _ => 0) := by
  refine ⟨continuous_const, initial I a, 0, stable_initial I a, invariant_initial I haj,
    fun x hx => ?_⟩
  simpa only [add_zero, Real.exp_zero, Complex.ofReal_one, one_mul] using initial_reads a hx

theorem Charged.shift (h : Charged a j U) (r : ℝ) : Charged a j (fun σ => U σ + r) := by
  obtain ⟨hc,P,t,hs,hi,hr⟩ := h
  refine ⟨hc.add continuous_const,P,t-r,hs,hi,?_⟩
  simpa only [add_assoc,add_sub_cancel] using hr

theorem Charged.edge (h : Charged a j U) (haj : a ≠ j) (i k : I) {τ : ℝ} (hτ : 0 ≤ τ) :
    Charged a j (fun σ => U σ + τ * ⟪(σ i).val,(σ k).val⟫_ℝ) := by
  classical
  let _ : Nonempty I := ⟨i⟩
  let f : I → ℝ := Pi.single i 1 + Pi.single k 1
  let c : Fin N → ℝ := fun _ => 1
  have hf (l : I) : 0 ≤ f l := by
    simp only [f, Pi.add_apply, Pi.single_apply]
    exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)
  suffices Charged a j (fun σ => U σ + (τ/2) * energy f c σ) by
    convert this.shift (-τ) using 1
    funext σ
    rw [show energy f c σ = 2 + 2 * ⟪(σ i).val,(σ k).val⟫_ℝ from energy_edge i k σ]
    ring
  obtain ⟨hc,P,r,hs,hi,hr⟩ := h
  have hv (l : Fin N) : spatial a f c l none = 0 := by simp [spatial]
  refine ⟨hc.add ((continuous_energy f c).const_mul _),_,r,
    hs.evolve hv (directions_spatial a hf (by simp [c])) (div_nonneg hτ zero_le_two),
    fun m => (hi m).evolve haj rfl _ _,fun x hx => ?_⟩
  obtain ⟨M,hM⟩ := hr x hx
  have hl := hM.evolve hx (beam_none f a) hv (div_nonneg hτ zero_le_two) (tendsto_level I)
  have he (σ : I → Spin N) :
      Complex.exp (((τ/2 : ℝ):ℂ) * gain a (beam f a) (spatial a f c) σ) *
          ((Real.exp (U σ+r) : ℂ) * Complex.exp (signal a x σ)) =
        (Real.exp (U σ + (τ/2) * energy f c σ + r) : ℂ) * Complex.exp (signal a x σ) := by
    rw [gain_spatial (show c a = 1 from rfl),← Complex.ofReal_mul,← Complex.ofReal_exp,
      ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,add_comm ((τ/2) * _),add_right_comm]
  simp_rw [he] at hl
  exact ⟨_,hl⟩

theorem Charged.edges {E : Type*} (h : Charged a j U) (haj : a ≠ j) (S : Finset E) (u v : E → I)
    {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) :
    Charged a j (fun σ => U σ + ∑ e ∈ S, J e * ⟪(σ (u e)).val,(σ (v e)).val⟫_ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert e S he ih =>
    convert ih.edge haj (u e) (v e) (hJ e) using 1
    funext σ
    rw [Finset.sum_insert he,add_assoc,add_comm (J e * _)]

/-- The complex weight with a real source. -/
def weight (a : Fin N) (x : Axis I N → ℝ) (U : (I → Spin N) → ℝ) (σ : I → Spin N) : ℂ :=
  (Real.exp (U σ) : ℂ) * Complex.exp (signal a x σ)

theorem continuous_complex_weight (x : Axis I N → ℝ) (hU : Continuous U) :
    Continuous (weight a x U) :=
  (Complex.continuous_ofReal.comp hU.rexp).mul (continuous_signal a x).cexp

theorem Charged.concave (h : Charged a j U) (haj : a ≠ j) {x : Axis I N → ℝ} (h1 : x none = 1)
    (hx : ∀ i, |x (some (i,a))| ≤ x (some (i,j))) (v : I → ℝ) :
    ((∫ σ, signal a (null a j v) σ * (signal a (null a j v) σ * weight a x U σ) ∂prior I N) *
      ∫ σ, weight a x U σ ∂prior I N).re ≤
        ((∫ σ, signal a (null a j v) σ * weight a x U σ ∂prior I N) *
          ∫ σ, signal a (null a j v) σ * weight a x U σ ∂prior I N).re := by
  obtain ⟨hc,P,r,hs,hi,hr⟩ := h
  obtain ⟨M,hM⟩ := hr x h1
  have hn : null a j v none = 0 := by simp [null]
  let c : ℂ := (Real.exp r : ℂ)
  have he (σ : I → Spin N) : (Real.exp (U σ + r) : ℂ) * Complex.exp (signal a x σ) =
      c * weight a x U σ := by
    rw [weight,Real.exp_add,Complex.ofReal_mul]
    ring
  have hm (s z : ℂ) : s * (c * z) = c * (s * z) := mul_left_comm _ _ _
  have h0 := hM.tendsto
  have h1' := (hM.differentiate hn).tendsto
  have h2 := ((hM.differentiate hn).differentiate hn).tendsto
  simp only [he,hm] at h0 h1' h2
  rw [integral_const_mul] at h0 h1' h2
  have hle := le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp (h2.mul h0))
    ((Complex.continuous_re.tendsto _).comp (h1'.mul h1')) (by
      filter_upwards [eventually_gt_atTop 0] with m hm
      simp only [Function.comp_apply,← Complex.ofReal_mul,Complex.ofReal_re]
      exact null_concave haj (hs m hm).1 (hs m hm).2 (hi m) hx v)
  have hre (A B : ℂ) : (c * A * (c * B)).re = Real.exp r * Real.exp r * (A * B).re := by
    rw [mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  rw [hre,hre] at hle
  exact le_of_mul_le_mul_left hle (mul_pos (Real.exp_pos r) (Real.exp_pos r))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
