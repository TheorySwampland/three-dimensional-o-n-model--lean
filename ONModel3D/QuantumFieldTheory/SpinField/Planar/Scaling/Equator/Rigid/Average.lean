module

public import UniqueCFT.Geometry.Cone.Moment
public import UniqueCFT.Geometry.Cone.Ray
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arcsine averages in the inverse length of the diamond. The upper
bound includes absolute integrability. Only strict lower tests at each
fixed interior angle will be needed to pass to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set UniqueCFT.Geometry.Cone
open scoped Topology Real ENNReal

def weight (c : ℝ) : ℝ := π * Real.sqrt (c * (1 - c))

def average (f : ℝ → ℝ) : ℝ := ∫ c in Ioo (0 : ℝ) 1, f c / weight c

def AtMost (f : ℝ → ℝ) (B : ℝ) : Prop :=
  IntegrableOn (fun c => f c / weight c) (Ioo 0 1) ∧ average f ≤ B

theorem weight_pos {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) : 0 < weight c :=
  mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos hc.1 (sub_pos.mpr hc.2)))

variable {f g : ℝ → ℝ} {B C t : ℝ}

theorem AtMost.congr (h : AtMost f B) (he : EqOn f g (Ioo 0 1)) (hb : B ≤ C) :
    AtMost g C := by
  have he' : EqOn (fun c => f c / weight c) (fun c => g c / weight c) (Ioo 0 1) :=
    fun c hc => congrArg (· / weight c) (he hc)
  exact ⟨(integrableOn_congr_fun he' measurableSet_Ioo).mp h.1,
    (setIntegral_congr_fun measurableSet_Ioo he').symm.trans_le (h.2.trans hb)⟩

/-- The approximating energy may vary with the spatial smearing.
No bound uniform in the angle or in the future tip is required. -/
theorem AtMost.limit {F : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hu : ∀ n, AtMost (F n) (b n)) (hb : Tendsto b atTop (𝓝 B))
    (hp : ∀ n c, c ∈ Ioo (0 : ℝ) 1 → 0 ≤ F n c)
    (hf : ∀ c ∈ Ioo (0 : ℝ) 1, 0 ≤ f c)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)))
    (hl : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ y < f c, ∀ᶠ n in atTop, y < F n c) :
    AtMost f B := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  let u (n : ℕ) (c : ℝ) := F n c / weight c
  let v (c : ℝ) := f c / weight c
  have hi (n) : Integrable (u n) μ := (hu n).1
  have ha : ∀ᵐ c ∂μ, c ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hn (n) : 0 ≤ᵐ[μ] u n :=
    ha.mono fun c hc => div_nonneg (hp n c hc) (weight_pos hc).le
  have hv : 0 ≤ᵐ[μ] v := ha.mono fun c hc => div_nonneg (hf c hc) (weight_pos hc).le
  have hw : Continuous weight := by unfold weight; fun_prop
  have hmv : AEStronglyMeasurable v μ :=
    (hm.aemeasurable.div hw.measurable.aemeasurable).aestronglyMeasurable
  have hB : 0 ≤ B := ge_of_tendsto hb (Eventually.of_forall fun n =>
    (integral_nonneg_of_ae (hn n)).trans (hu n).2)
  have hlim : (∫⁻ c, ENNReal.ofReal (v c) ∂μ) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_)
    · apply lintegral_mono_ae
      filter_upwards [ha] with c hc
      refine (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr ?_
      intro y hy
      have hyt : y ≠ ∞ := (hy.trans ENNReal.ofReal_lt_top).ne
      have hy' : y.toReal < v c := by
        by_contra! h
        exact hy.not_ge ((ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hyt))
      filter_upwards [hl c hc _ ((lt_div_iff₀ (weight_pos hc)).mp hy')] with n hn'
      exact (ENNReal.ofReal_toReal hyt).symm.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
          ((lt_div_iff₀ (weight_pos hc)).mpr hn'))
    · refine (liminf_le_liminf ?_).trans_eq (ENNReal.tendsto_ofReal hb).liminf_eq
      filter_upwards with n
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
      exact ENNReal.ofReal_le_ofReal (hu n).2
  have hI : Integrable v μ := ⟨hmv, (hasFiniteIntegral_iff_ofReal hv).mpr
    (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hv, ENNReal.ofReal_le_ofReal_iff hB] at hlim
  exact ⟨hI, hlim⟩

/-- The equivalent Abel integral at physical tip coordinates. -/
theorem AtMost.ray {a Y E : ℝ} {L : ℝ → ℝ} (ht : 0 < a + Y)
    (h : AtMost (fun c => L ((a + Y) / c - a)) E) :
    let k := fun b => L b * Real.sqrt (a + Y) / (π * (a + b) * Real.sqrt (b - Y))
    IntegrableOn k (Ioi Y) ∧ (∫ b in Ioi Y, k b) ≤ E := by
  let T := a + Y
  let R := fun u => L (u - a)
  let b := average fun c => R (T / c)
  have hav : AverageAt R T b := ⟨h.1, rfl⟩
  obtain ⟨hi, he⟩ := hav.ray ht
  let f := fun u => R u / u * UniqueCFT.Abel.kernel (u - T)
  let k := fun x => L x * Real.sqrt T / (π * (a + x) * Real.sqrt (x - Y))
  have hk : k = fun x => (Real.sqrt T / π) * f (a + x) := by
    funext x
    simp only [k, f, R, T, add_sub_cancel_left, UniqueCFT.Abel.kernel,
      show a + x - (a + Y) = x - Y by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change IntegrableOn k (Ioi Y) ∧ (∫ x in Ioi Y, k x) ≤ E
  have hz (x : ℝ) (hx : x ∉ Ioi Y) : k x = 0 := by
    have hxy : x ≤ Y := not_lt.mp hx
    rw [hk]
    change Real.sqrt T / π * f (a + x) = 0
    rw [show f (a + x) = 0 from by
      unfold f T
      rw [UniqueCFT.Abel.kernel_zero (sub_nonpos.mpr (by linarith)), mul_zero], mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, hk, integral_const_mul,
    integral_add_left_eq_self f a]
  refine ⟨((hi.comp_add_left a).const_mul _).integrableOn, ?_⟩
  have hp : 0 < T := ht
  have hs : 0 < Real.sqrt T := by positivity
  change Real.sqrt T / π * (∫ u, R u / u * UniqueCFT.Abel.kernel (u - T)) ≤ E
  rw [he, ← mul_assoc, div_mul_div_cancel₀ Real.pi_pos.ne', div_self hs.ne', one_mul]
  exact h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
