module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth
import UniqueCFT.Field.AnalyticGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The separated configurations in the punctured unit ball are connected.
A radial change of coordinates maps the unbounded separated locus onto them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template

open Filter QFTInfra.Foundation Stress.Geometry Stress.Insertion.Radial
open scoped Topology

private def squeeze (x : Point 2) : Point 2 := (1 + radius x)⁻¹ • x

private theorem radius_nonneg (x : Point 2) : 0 ≤ radius x := Real.sqrt_nonneg _

private theorem radius_squeeze (x : Point 2) :
    radius (squeeze x) = radius x / (1 + radius x) := by
  have h : 0 < 1 + radius x := by linarith [radius_nonneg x]
  rw [squeeze, radius_smul (inv_pos.mpr h).le, div_eq_inv_mul]

private theorem expand_squeeze (x : Point 2) :
    (1 - radius (squeeze x))⁻¹ • squeeze x = x := by
  have h : 0 < 1 + radius x := by linarith [radius_nonneg x]
  rw [radius_squeeze, squeeze, smul_smul]
  have he : 1 - radius x / (1 + radius x) = (1 + radius x)⁻¹ := by
    field_simp
    linarith
  rw [he, inv_inv, mul_inv_cancel₀ h.ne', one_smul]

private theorem squeeze_expand {x : Point 2} (hx : radius x < 1) :
    squeeze ((1 - radius x)⁻¹ • x) = x := by
  have h : 0 < 1 - radius x := sub_pos.mpr hx
  rw [squeeze, radius_smul (inv_pos.mpr h).le, smul_smul]
  have he : 1 + (1 - radius x)⁻¹ * radius x = (1 - radius x)⁻¹ := by
    field_simp
    linarith
  rw [he, inv_inv, mul_inv_cancel₀ h.ne', one_smul]

private theorem squeeze_injective : Function.Injective squeeze :=
  (show Function.LeftInverse (fun x : Point 2 => (1 - radius x)⁻¹ • x) squeeze
    from expand_squeeze).injective

private theorem squeeze_continuous : Continuous squeeze := by
  refine (Continuous.inv₀ (continuous_const.add continuous_radius) fun x => ?_).smul continuous_id
  change 1 + radius x ≠ 0
  linarith [radius_nonneg x]

theorem good_preconnected (n : ℕ) : IsPreconnected {x : Config 2 n | Good x} := by
  let f (x : Config 2 (n+1)) : Config 2 n := fun i => squeeze (x i.succ - x 0)
  have hzero : squeeze 0 = 0 := by simp [squeeze]
  have he : {x : Config 2 n | Good x} = f '' {x | Function.Injective x} := by
    ext y
    constructor
    · intro hy
      change Good y at hy
      let z (i : Fin n) := (1 - radius (y i))⁻¹ • y i
      have hz (i : Fin n) : squeeze (z i) = y i := squeeze_expand (hy.2.2 i)
      refine ⟨Fin.cons 0 z, Fin.cons_injective_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨i, hi⟩
        apply hy.2.1 i
        rw [← hz i, hi, hzero]
      · intro i j hij
        exact hy.1 (by rw [← hz i, ← hz j, hij])
      · funext i
        simpa only [f, Fin.cons_succ, Fin.cons_zero, sub_zero] using hz i
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i j hij => Fin.succ_injective n (hx (sub_left_injective
        (squeeze_injective hij))), fun i hi => ?_, fun i => ?_⟩
      · rw [← hzero] at hi
        exact Fin.succ_ne_zero i (hx (sub_eq_zero.mp (squeeze_injective hi)))
      · change radius (squeeze _) < 1
        rw [radius_squeeze]
        exact (div_lt_one (by linarith [radius_nonneg (x i.succ - x 0)])).mpr (by linarith)
  rw [he]
  refine (UniqueCFT.isPreconnected_distinct_config _).image f
    (continuous_pi fun i => ?_).continuousOn
  exact squeeze_continuous.comp ((continuous_apply i.succ).sub (continuous_apply 0))

theorem eventually_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (n : ℕ) :
    ∃ p : Config 2 n, Good p ∧ ∀ᶠ x in 𝓝 p,
      Good x ∧ ∀ i, a < radius (x i) ∧ radius (x i) < b := by
  let r (i : Fin n) : ℝ := a + (b - a) * ((i.val + 1 : ℝ) / (n + 1))
  have hr (i : Fin n) : a < r i ∧ r i < b := by
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    have hq : (i.val + 1 : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab) (by positivity)), by
      dsimp only [r]
      linarith only [mul_lt_mul_of_pos_left hq (sub_pos.mpr hab)]⟩
  let p (i : Fin n) : Point 2 := r i • axisTime
  have hp (i : Fin n) : radius (p i) = r i := by
    change radius (r i • axisTime) = r i
    rw [radius_smul (ha.trans (hr i).1.le), radius_axisTime, mul_one]
  have hg : Good p := by
    refine ⟨fun i j hij => ?_, fun i hi => ?_, fun i => (hp i).trans_lt ((hr i).2.trans hb)⟩
    · have h := congrFun hij 0
      simp only [p, Pi.smul_apply, axisTime_zero, smul_eq_mul, mul_one] at h
      have hne : (b-a) / (n + 1) ≠ 0 := ne_of_gt (by positivity)
      apply Fin.ext
      have h₂ : ((i.val : ℝ) - j.val) * ((b-a) / (n + 1)) = 0 := by
        dsimp only [r] at h
        linear_combination h
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hne)
    · have h := congrFun hi 0
      simp only [p, Pi.smul_apply, axisTime_zero, smul_eq_mul, mul_one, Pi.zero_apply] at h
      exact (ha.trans_lt (hr i).1).ne' h
  refine ⟨p, hg, hg.eventually.and (eventually_all.mpr fun i => ?_)⟩
  have h := (continuous_radius.comp (continuous_apply i)).tendsto p
  exact (h.eventually_const_lt ((hr i).1.trans_eq (hp i).symm)).and
    (h.eventually_lt_const ((hp i).trans_lt (hr i).2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template
end
