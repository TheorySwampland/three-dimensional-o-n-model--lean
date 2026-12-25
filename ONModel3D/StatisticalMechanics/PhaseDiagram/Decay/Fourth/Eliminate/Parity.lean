module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Concentrate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Taylor
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A local form in two even functions which is invariant under small translations and
homogeneous of an odd order vanishes: the expansion of an even function has no odd terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open InnerProductSpace Filter MeasureTheory
open scoped ContDiff Laplacian Topology

variable {S : Form} {f p q r u χ : Space → ℝ}

/-- An expansion in even powers has no limit at odd order. -/
theorem even_limit {a b C L μ : ℝ} {e : ℕ → ℝ} (hμ : μ = 8 ∨ μ = 2)
    (he : ∀ n, |e n| ≤ C * (1/16)^n)
    (h : Tendsto (fun n => μ^n * (a + (1/4)^n * b + e n)) atTop (𝓝 L)) : L = 0 := by
  have hp {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hs {t : ℝ} (h0 : 0 < t) (h1 : t < 16) : Tendsto (fun n : ℕ => t^n * e n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C * (t/16)^n) (fun n => ?_)
      (by simpa using (hp (t := t/16) (by positivity) (by linarith)).const_mul C)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (he n) (by positivity)).trans_eq ?_
    rw [div_pow,div_pow,one_pow]; ring
  have hq {t s : ℝ} (n : ℕ) (hts : t * s = 1) (x : ℝ) : t^n * (s^n * x) = x := by
    rw [← mul_assoc,← mul_pow,hts,one_pow,one_mul]
  have ha : a = 0 := by
    have h1 : Tendsto (fun n : ℕ => a + (1/4)^n * b + e n) atTop (𝓝 a) := by
      have h1 := (((hp (t := 1/4) (by norm_num) (by norm_num)).mul_const b).const_add a).add
        (hs one_pos (by norm_num))
      rw [zero_mul,add_zero,add_zero] at h1
      exact h1.congr fun n => by rw [one_pow,one_mul]
    have h2 := (hp (t := μ⁻¹) (by rcases hμ with rfl | rfl <;> norm_num)
      (by rcases hμ with rfl | rfl <;> norm_num)).mul h
    rw [zero_mul] at h2
    refine tendsto_nhds_unique h1 (h2.congr fun n => hq n ?_ _)
    rcases hμ with rfl | rfl <;> norm_num
  subst ha
  rcases hμ with rfl | rfl
  · have h1 : Tendsto (fun n : ℕ => b + 4^n * e n) atTop (𝓝 b) := by
      simpa using (hs (t := 4) (by norm_num) (by norm_num)).const_add b
    have h2 := (hp (t := 1/2) (by norm_num) (by norm_num)).mul h
    rw [zero_mul] at h2
    have hb : b = 0 := tendsto_nhds_unique h1 (h2.congr fun n => by
      have h3 : ((1:ℝ)/2)^n * 8^n = 4^n := by rw [← mul_pow]; norm_num
      have h4 := hq (t := 4) (s := 1/4) n (by norm_num) b
      rw [← mul_assoc,h3,zero_add,mul_add,h4])
    subst hb
    exact tendsto_nhds_unique h ((hs (t := 8) (by norm_num) (by norm_num)).congr fun n => by ring)
  · have h1 := ((hp (t := 1/2) (by norm_num) (by norm_num)).mul_const b).add
      (hs (t := 2) (by norm_num) (by norm_num))
    rw [zero_mul,zero_add] at h1
    refine tendsto_nhds_unique h (h1.congr fun n => ?_)
    have h3 : (2:ℝ)^n * (1/4)^n = (1/2)^n := by rw [← mul_pow]; norm_num
    rw [zero_add,mul_add,← mul_assoc,h3]

/-- An even cutoff. -/
theorem exists_cut {s t : ℝ} (hs : 0 < s) (hst : s < t) : ∃ X : Space → ℝ, Core t X ∧
    (∀ x, ‖x‖ ≤ s → X x = 1) ∧ (∀ x, 0 ≤ X x) ∧ (∀ x, X (-x) = X x) ∧ 0 < ∫ x, X x := by
  let Y : ContDiffBump (0:Space) := ⟨s,t,hs,hst⟩
  refine ⟨Y,⟨⟨Y.contDiff,Y.hasCompactSupport⟩,fun x hx => ?_⟩,
    fun x hx => Y.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx),fun _ => Y.nonneg,
    fun x => Y.neg x,Y.integral_pos⟩
  have : x ∈ Function.support Y := hx
  rw [Y.support_eq,mem_ball_zero_iff] at this
  exact this.le

/-- Multiplication by a cutoff does not change the form with a smaller bump. -/
theorem cut_local (hl : Local S) (hf : Shell f) (hu : Core (1/16) u)
    (hχ : ContDiff ℝ ∞ χ) {s t : ℝ} (hst : s < t) (h1 : ∀ x, ‖x‖ < t → χ x = 1)
    (hr : Core (1/8) r) (hs : ∀ x, r x ≠ 0 → ‖x‖ ≤ s) :
    S (Δ fun x => χ x * u x) (Δ r) f f = S (Δ u) (Δ r) f f := by
  have hc : Core (1/8) fun x => u x - χ x * u x :=
    ⟨⟨hu.smooth.smooth.sub (hχ.mul hu.smooth.smooth),hu.smooth.compact.sub
      hu.smooth.compact.mul_left⟩,fun x hx => (hu.inside x fun h => hx (by rw [h]; ring)).trans
        (by norm_num)⟩
  have hd : Disjoint (tsupport fun x => u x - χ x * u x) (tsupport r) := by
    have e1 : (tsupport fun x => u x - χ x * u x) ⊆ {x | t ≤ ‖x‖} := closure_minimal
      (fun x hx => not_lt.mp fun h => hx (by change u x - χ x * u x = 0; rw [h1 x h]; ring))
      (isClosed_le continuous_const continuous_norm)
    have e2 : tsupport r ⊆ {x | ‖x‖ ≤ s} := closure_minimal (fun x hx => hs x hx)
      (isClosed_le continuous_norm continuous_const)
    exact Set.disjoint_left.mpr fun x h1 h2 => absurd ((e1 h1).trans (e2 h2)) (not_le.mpr hst)
  have h0 := hl _ _ _ _ hc.smooth hr.smooth hf.smooth hf.smooth hc.inside hr.inside hd
    hf.outside hf.outside
  have he : (Δ fun x => u x - χ x * u x) = Δ u - Δ fun x => χ x * u x := funext fun x =>
    ContDiffAt.laplacian_sub (hu.smooth.smooth.contDiffAt.of_le (by simp))
      ((hχ.mul hu.smooth.smooth).contDiffAt.of_le (by simp))
  rw [he,sub_first] at h0
  linarith

theorem parity (hS : Homogeneous S) (hl : Local S) (hf : Shell f) (hm : Fixed S f) {l : ℝ}
    (h8 : 8 * l = 8 ∨ 8 * l = 2) (hz : ∀ p q : Space → ℝ, Core (1/8) p → Core (1/8) q → ∀ n,
      S (Δ (zoom n p)) (Δ (zoom n q)) f f = l^n * S (Δ p) (Δ q) f f)
    (hp : Core (1/32) p) (hq : Core (1/32) q) (ep : ∀ x, p (-x) = p x)
    (eq : ∀ x, q (-x) = q x) : S (Δ p) (Δ q) f f = 0 := by
  obtain ⟨R,hR,_,_,_,pR⟩ := exists_cut (s := 1/128) (t := 1/64) (by norm_num) (by norm_num)
  obtain ⟨X,hX,X1,_,_,_⟩ := exists_cut (s := 1/32) (t := 1/16) (by norm_num) (by norm_num)
  have hu : Core (1/16) (blend q p) := (blend_core hq hp).mono (by norm_num)
  have hR8 : Core (1/8) R := hR.mono (by norm_num)
  have wf := hf.smooth.window
  obtain ⟨G,C,pC,hG⟩ := cut_expansion hX.smooth
    (fun x hx => (hX.inside x hx).trans (by norm_num)) hu.smooth (blend_even ep eq)
  let v (n : ℕ) (y : Space) : ℝ := X y * blend q p (((2:ℝ)^n)⁻¹ • y - 0)
  have h2 (n : ℕ) : (0:ℝ) < 2^n := by positivity
  have hv (n : ℕ) : Core (1/8) (v n) :=
    ⟨⟨hX.smooth.smooth.mul (hu.smooth.affine (inv_ne_zero (h2 n).ne') 0).smooth,
      hX.smooth.compact.mul_right⟩,fun x hx => (hX.inside x (left_ne_zero_of_mul hx)).trans
        (by norm_num)⟩
  have e1 (n : ℕ) : S (Δ (blend q p)) (Δ (zoom n R)) f f = l^n * S (Δ (v n)) (Δ R) f f := by
    rw [← hz _ _ (hv n) hR8]
    have h3 : zoom n (v n) = fun x => zoom n X x * blend q p x := funext fun x => by
      simp only [zoom,v,sub_zero]
      rw [inv_smul_smul₀ (h2 n).ne']
    rw [h3]
    have hR' := hR8.zoomed (by norm_num) n
    refine (cut_local hl hf hu (hX.smooth.affine (h2 n).ne' 0).smooth (s := 1/64/2^n)
      (t := 1/32/2^n) (div_lt_div_of_pos_right (by norm_num) (h2 n)) (fun x hx => ?_)
      hR' (hR.dilate n).inside).symm
    refine X1 _ ?_
    rw [sub_zero,norm_smul,Real.norm_of_nonneg (h2 n).le]
    exact ((lt_div_iff₀' (h2 n)).mp hx).le
  let K (y : Space) : ℝ := S (fun x => (Δ q) (x - y)) (Δ p) f f
  have hK : Continuous K := shift_continuous hS hq.smooth.laplacian hp.smooth.laplacian.window wf wf
  have e2 (n : ℕ) : S (Δ (blend q p)) (Δ (zoom n R)) f f = ∫ y, zoom n R y * K y :=
    blend_exchange hS hf.smooth hm hp hq eq ((hR.zoomed (by norm_num) n).mono (by norm_num))
  have lim := concentrate (hR.mono (by norm_num)) hK
  let T (g : Space → ℝ) : ℝ := S g (Δ R) f f
  obtain ⟨r1,c1,_,p1,h1⟩ := hR.smooth.laplacian.window.exists_disk
  obtain ⟨r2,c2,_,p2,h2'⟩ := wf.exists_disk
  set Z := max 1 (max r1 r2)
  let e (n : ℕ) : ℝ := S (fun x => (Δ (v n)) x - (blend q p 0 * (Δ X) x +
    (((2:ℝ)^n)⁻¹)^2 * G x)) (Δ R) f f
  have he (n : ℕ) : |e n| ≤ (C * c1 * c2 * c2 * S (disk Z) (disk Z) (disk Z) (disk Z)) *
      (1/16)^n := by
    have i0 : (0:ℝ) ≤ ((2:ℝ)^n)⁻¹ := (inv_pos.mpr (h2 n)).le
    have i4 : (((2:ℝ)^n)⁻¹)^4 = (1/16)^n := by
      rw [← inv_pow,← pow_mul,mul_comm,pow_mul]; norm_num
    refine (hS.abs_le_scale (disk_window Z) (show 0 ≤ C * (((2:ℝ)^n)⁻¹)^4 by positivity) p1 p2 p2
      (fun x => ?_) (h1 Z (by simp [Z])) (h2' Z (by simp [Z])) (h2' Z (by simp [Z]))).trans_eq
      (by rw [i4]; ring)
    exact (hG _ i0 (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) x).trans
      (mul_le_mul_of_nonneg_left (disk_mono (le_max_left _ _) x) (by positivity))
  have e3 (n : ℕ) : S (Δ (v n)) (Δ R) f f =
      blend q p 0 * T (Δ X) + (1/4)^n * T G + e n := by
    have i2 : (((2:ℝ)^n)⁻¹)^2 = (1/4)^n := by rw [← inv_pow,← pow_mul,mul_comm,pow_mul]; norm_num
    have h3 : Δ (v n) = (blend q p 0 • Δ X + (1/4:ℝ)^n • G) + fun x => (Δ (v n)) x -
        (blend q p 0 * (Δ X) x + (((2:ℝ)^n)⁻¹)^2 * G x) := funext fun x => by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,i2]
      ring
    conv_lhs => rw [h3]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have h4 : K 0 * ∫ y, R y = 0 := by
    refine even_limit (μ := 8*l) (a := blend q p 0 * T (Δ X)) (b := T G) h8 he (lim.congr fun n => ?_)
    rw [← e2,e1,e3,mul_pow,mul_assoc]
  have h5 : K 0 = S (Δ p) (Δ q) f f := by
    simp only [K,sub_zero]
    exact hS.swap _ _ _ _
  rw [← h5]
  exact (mul_eq_zero.mp h4).resolve_right pR.ne'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
