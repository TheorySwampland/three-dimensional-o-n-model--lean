module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Atom.Support
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation.Whole
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.Linarith

/-! Every invariant part of a compact positive operator that keeps the cone contains an
indecomposable part with a nonnegative top eigenvector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut cut_ae cut_adjoint)
open MeasureTheory Module.End
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

local notation "L" => Lp ℂ 2 μ

omit [IsFiniteMeasure μ] in
/-- The top eigenvalue on an invariant part. -/
private theorem exists_top_value {K : L →L[ℂ] L} (hs : K.adjoint = K) (hc : IsCompactOperator K)
    (hp : ∀ x, x ≠ 0 → 0 < (⟪x, K x⟫_ℂ).re) {t : Set X} {ht : MeasurableSet t} (h : Commute (cut μ t ht) K)
    (hne : cut μ t ht ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (∃ x, x ≠ 0 ∧ cut μ t ht x = x ∧ K x = (c : ℂ) • x) ∧
      ∀ y, ‖K (cut μ t ht y)‖ ≤ c * ‖cut μ t ht y‖ := by
  let p := cut μ t ht
  let T : L →L[ℂ] L := K * p
  have hpp (y : L) : p (p y) = p y := DFunLike.congr_fun (cut_split (μ := μ) t ht).1 y
  have hT : T.adjoint = T := by
    have h₁ : T.adjoint = p.adjoint * K.adjoint := ContinuousLinearMap.adjoint_comp K p
    rw [h₁, hs, cut_adjoint]
    exact h.eq
  have hsa : IsSelfAdjoint T := hT
  have hcT : IsCompactOperator T := hc.comp_clm p
  have hT₀ : T ≠ 0 := by
    intro h₀
    refine hne (ContinuousLinearMap.ext fun y => ?_)
    by_contra hy
    have h₁ : K (p y) = 0 := DFunLike.congr_fun h₀ y
    have h₂ := hp (p y) hy
    rw [h₁, inner_zero_right] at h₂
    exact lt_irrefl _ h₂
  have hn : 0 < ‖T‖ := norm_pos_iff.mpr hT₀
  have : Nontrivial (L →L[ℂ] L) := ⟨T, 0, hT₀⟩
  obtain ⟨m, hm, hr⟩ := spectrum.exists_eNorm_eq_spectralRadius T
  rw [T.spectralRadius_eq_eNorm hsa] at hr
  have hr' : ‖m‖ = ‖T‖ := by
    rw [← toReal_eNorm m, ← toReal_eNorm T, hr]
  have hm₀ : m ≠ 0 := fun h₀ => by rw [h₀, norm_zero] at hr'; exact hn.ne hr'
  obtain ⟨x, hx, hx₀⟩ := ((hcT.hasEigenvalue_iff_mem_spectrum hm₀).mpr hm).exists_hasEigenvector
  have hx' : T x = m • x := mem_eigenspace_iff.mp hx
  have hpx : p x = x := by
    have h₁ : p (T x) = T x := by
      have h₂ : T x = p (K x) := (DFunLike.congr_fun h.eq x).symm
      rw [h₂, hpp]
    rw [hx', map_smul] at h₁
    exact smul_right_injective _ hm₀ h₁
  have hKx : K x = m • x := by
    rw [← hx']
    change K x = K (p x)
    rw [hpx]
  have h₁ := hp x hx₀
  rw [hKx, inner_smul_right, inner_self_eq_norm_sq_to_K] at h₁
  have hreal : (starRingEnd ℂ) m = m := by
    have h₂ : ⟪K x, x⟫_ℂ = ⟪x, K x⟫_ℂ := by
      have h₃ := K.adjoint_inner_left x x
      rwa [hs] at h₃
    rw [hKx, inner_smul_left, inner_smul_right] at h₂
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hx₀) h₂
  have hm' : m = ((m.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp hreal).symm
  have hpos : 0 < m.re := by
    rw [hm'] at h₁
    change 0 < (((m.re : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2).re at h₁
    rw [Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re] at h₁
    exact pos_of_mul_pos_left h₁ (sq_nonneg _)
  have hT' : m.re = ‖T‖ := by
    rw [← hr', hm', Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.ofReal_re]
  refine ⟨‖T‖, hn, ⟨x, hx₀, hpx, by rw [hKx, ← hT', ← hm']⟩, fun y => ?_⟩
  have h₂ := T.le_opNorm (p y)
  change ‖K (p (p y))‖ ≤ _ at h₂
  rwa [hpp] at h₂

/-- The vectors of an invariant part with one eigenvalue. -/
private noncomputable def part (K : L →L[ℂ] L) (c : ℝ) (q : Set X) (hq : MeasurableSet q) : Submodule ℂ L :=
  eigenspace K.toLinearMap (c : ℂ) ⊓ LinearMap.ker (cut μ q hq - 1).toLinearMap

omit [IsFiniteMeasure μ] in
private theorem mem_part {K : L →L[ℂ] L} {c : ℝ} {q : Set X} {hq : MeasurableSet q} {x : L} :
    x ∈ part K c q hq ↔ K x = (c : ℂ) • x ∧ cut μ q hq x = x := by
  rw [part, Submodule.mem_inf, mem_eigenspace_iff, LinearMap.mem_ker]
  exact and_congr Iff.rfl sub_eq_zero

/-- An invariant part contains a real eigenvector. -/
private theorem real_part {K : L →L[ℂ] L} (hk : Keeps K) {c : ℝ} {q : Set X} {hq : MeasurableSet q}
    (h : part K c q hq ≠ ⊥) : ∃ w ∈ part K c q hq, w ≠ 0 ∧ ∀ᵐ z ∂μ, (w z).im = 0 := by
  let C := Equator.Rigid.Special.Axis.Dilation.Reality.square μ
  have hC (x : L) := Equator.Rigid.Special.Axis.Dilation.Reality.square_ae μ x
  have hfix {x : L} (hx : x ∈ positive μ) : C.act x = x := by
    apply Lp.ext
    filter_upwards [hx, hC x] with z h₁ h₂
    rw [h₂]
    exact Complex.conj_eq_iff_im.mpr h₁.2
  have hKC (x : L) : K (C.act x) = C.act (K x) := by
    have h₁ : C.push K = K := ext_positive fun y hy => by
      change C.act (K (C.act y)) = K y
      rw [hfix hy, hfix (hk y hy)]
    have h₂ : C.act (K (C.act (C.act x))) = K (C.act x) := DFunLike.congr_fun h₁ (C.act x)
    rw [C.twice] at h₂
    exact h₂.symm
  have hqC (x : L) : cut μ q hq (C.act x) = C.act (cut μ q hq x) := by
    apply Lp.ext
    filter_upwards [cut_ae μ q hq (C.act x), hC x, hC (cut μ q hq x), cut_ae μ q hq x] with z h₁ h₂ h₃ h₄
    rw [h₁, h₃, h₄]
    by_cases hz : z ∈ q
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, h₂]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, map_zero]
  have hmem {x : L} (hx : x ∈ part K c q hq) : C.act x ∈ part K c q hq := by
    rw [mem_part] at hx ⊢
    refine ⟨?_, by rw [hqC, hx.2]⟩
    rw [hKC, hx.1, map_smulₛₗ, Complex.conj_ofReal]
  obtain ⟨y, hy, hy₀⟩ := (Submodule.ne_bot_iff _).mp h
  have him (x : L) : ∀ᵐ z ∂μ, ((x + C.act x : L) z).im = 0 := by
    filter_upwards [Lp.coeFn_add x (C.act x), hC x] with z h₁ h₂
    rw [h₁, Pi.add_apply, h₂, Complex.add_im, Complex.conj_im, add_neg_cancel]
  by_cases h₁ : y + C.act y = 0
  · let x := Complex.I • y
    have hx : x ∈ part K c q hq := Submodule.smul_mem _ _ hy
    refine ⟨x + C.act x, Submodule.add_mem _ hx (hmem hx), ?_, him x⟩
    have h₂ : C.act y = -y := (neg_eq_of_add_eq_zero_right h₁).symm
    have h₃ : x + C.act x = (2 * Complex.I) • y := by
      change Complex.I • y + C.act (Complex.I • y) = _
      rw [map_smulₛₗ, h₂, Complex.conj_I, smul_neg, neg_smul, neg_neg, two_mul, add_smul]
    rw [h₃]
    exact smul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hy₀
  · exact ⟨_, Submodule.add_mem _ hy (hmem hy), h₁, him y⟩

/-- Every invariant part contains an indecomposable nonnegative top eigenvector. -/
theorem exists_atom {K : L →L[ℂ] L} (hk : Keeps K) (hs : K.adjoint = K) (hc : IsCompactOperator K)
    (hp : ∀ x, x ≠ 0 → 0 < (⟪x, K x⟫_ℂ).re) {t : Set X} {ht : MeasurableSet t} (h : Commute (cut μ t ht) K)
    (hne : cut μ t ht ≠ 0) :
    ∃ (v : L) (c : ℝ) (s : Set X) (ms : MeasurableSet s), 0 < c ∧ v ∈ positive μ ∧ ‖v‖ = 1 ∧ K v = (c : ℂ) • v ∧
      Commute (cut μ s ms) K ∧ cut μ s ms v = v ∧ (∀ x, ‖K (cut μ s ms x)‖ ≤ c * ‖cut μ s ms x‖) ∧
      (∀ x ∈ positive μ, cut μ s ms x ≠ 0 → 0 < (⟪cut μ s ms x, v⟫_ℂ).re) ∧
      (∀ r hr, Commute (cut μ r hr) K → cut μ r hr v = v ∨ cut μ r hr v = 0) ∧ cut μ t ht v = v := by
  classical
  obtain ⟨c, hc₀, ⟨x, hx₀, hx₁, hx₂⟩, hb⟩ := exists_top_value hs hc hp h hne
  let Q (n : ℕ) : Prop := ∃ (q : Set X) (hq : MeasurableSet q), Commute (cut μ q hq) K ∧
    (∀ y, cut μ t ht (cut μ q hq y) = cut μ q hq y) ∧ part K c q hq ≠ ⊥ ∧ Module.finrank ℂ (part K c q hq) = n
  have hQ : ∃ n, Q n := ⟨_, t, ht, h, fun y => DFunLike.congr_fun (cut_split (μ := μ) t ht).1 y,
    (Submodule.ne_bot_iff _).mpr ⟨x, mem_part.mpr ⟨hx₂, hx₁⟩, hx₀⟩, rfl⟩
  obtain ⟨q, hq, hqK, hqt, hqn, hqd⟩ := Nat.find_spec hQ
  have : FiniteDimensional ℂ (eigenspace K.toLinearMap (c : ℂ)) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hc _ (Complex.ofReal_ne_zero.mpr hc₀.ne')
  have hfin : FiniteDimensional ℂ (part K c q hq) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨w, hw, hw₀, hwr⟩ := real_part hk hqn
  rw [mem_part] at hw
  obtain ⟨g, mg, ha, hy, hy'⟩ := abs_exists hwr
  let a := sign g mg w
  have hna : ‖a‖ = ‖w‖ := sign_norm g mg w
  have hqa : cut μ q hq a = a := by
    have h₁ : Commute (sign g mg) (cut μ q hq) := (cut_commute g q mg hq).sub_left (cut_commute gᶜ q mg.compl hq)
    have h₂ : sign g mg (cut μ q hq w) = cut μ q hq (sign g mg w) := DFunLike.congr_fun h₁.eq w
    rw [hw.2] at h₂
    exact h₂.symm
  have hta : cut μ t ht a = a := by rw [← hqa, hqt]
  have hea : K a = (c : ℂ) • a := abs_eigen hk hs hc₀.le hw.1 hna (by rw [← hta]; exact hb a) hy hy'
  have hn₀ : 0 < ‖a‖ := by rw [hna]; exact norm_pos_iff.mpr hw₀
  let v : L := ((‖a‖⁻¹ : ℝ) : ℂ) • a
  have hv : v ∈ positive μ := Planar.Recovery.Plane.Arm.Collar.positive_smul (inv_nonneg.mpr hn₀.le) ha
  have hv₁ : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn₀.le), inv_mul_cancel₀ hn₀.ne']
  have hev : K v = (c : ℂ) • v := by rw [map_smul, hea, smul_comm]
  have hqv : cut μ q hq v = v := by rw [map_smul, hqa]
  have htv : cut μ t ht v = v := by rw [map_smul, hta]
  have hsv := support_commute hk hs hv hev
  have hst : cut μ t ht * cut μ (support v) (support_measurable v) = cut μ (support v) (support_measurable v) := by
    have h₁ : cut μ (support v) (support_measurable v) * cut μ tᶜ ht.compl = 0 := zero_of_positive fun y hy => by
      refine cut_of_orthogonal hv (cut_positive _ _ _ hy) ?_
      have h₂ := (cut μ t ht).adjoint_inner_left (cut μ tᶜ ht.compl y) v
      have h₃ : cut μ t ht (cut μ tᶜ ht.compl y) = 0 := DFunLike.congr_fun (cut_split (μ := μ) t ht).2.2.1 y
      rw [cut_adjoint, htv, h₃, inner_zero_right] at h₂
      exact congrArg Complex.re h₂
    have h₂ := (cut_split (μ := μ) t ht).2.2.2
    rw [(cut_commute t _ ht (support_measurable v)).eq]
    calc
      _ = cut μ (support v) (support_measurable v) * (cut μ t ht + cut μ tᶜ ht.compl) := by rw [mul_add, h₁, add_zero]
      _ = _ := by rw [h₂, mul_one]
  refine ⟨v, c, support v, support_measurable v, hc₀, hv, hv₁, hev, hsv, cut_support hv, fun y => ?_, fun y hy hy₀ => ?_,
    fun r hr hrK => ?_, htv⟩
  · have h₁ := hb (cut μ (support v) (support_measurable v) y)
    rwa [show cut μ t ht (cut μ (support v) (support_measurable v) y) = _ from DFunLike.congr_fun hst y] at h₁
  · have h₁ := cut_positive _ (support_measurable v) y hy
    refine lt_of_le_of_ne (inner_positive h₁ hv).1 fun h₂ => hy₀ ?_
    have h₃ := cut_of_orthogonal hv h₁ (by rw [← inner_conj_symm, Complex.conj_re]; exact h₂.symm)
    rwa [show cut μ (support v) (support_measurable v) (cut μ (support v) (support_measurable v) y) = _ from
      DFunLike.congr_fun (cut_split (μ := μ) _ (support_measurable v)).1 y] at h₃
  · by_contra hn
    obtain ⟨hn₁, hn₂⟩ := not_or.mp hn
    have hm : cut μ (q ∩ r) (hq.inter hr) = cut μ q hq * cut μ r hr :=
      (Planar.Recovery.Plane.Arm.Product.cut_mul μ q r hq hr).symm
    have hrr (y : L) : cut μ r hr (cut μ r hr y) = cut μ r hr y := DFunLike.congr_fun (cut_split (μ := μ) r hr).1 y
    have hqq (y : L) : cut μ q hq (cut μ q hq y) = cut μ q hq y := DFunLike.congr_fun (cut_split (μ := μ) q hq).1 y
    have hqr (y : L) : cut μ q hq (cut μ r hr y) = cut μ r hr (cut μ q hq y) :=
      DFunLike.congr_fun (cut_commute q r hq hr).eq y
    have happ (y : L) : cut μ (q ∩ r) (hq.inter hr) y = cut μ q hq (cut μ r hr y) := DFunLike.congr_fun hm y
    have h₁ : cut μ r hr v ∈ part K c (q ∩ r) (hq.inter hr) := mem_part.mpr ⟨by
      rw [show K (cut μ r hr v) = cut μ r hr (K v) from (DFunLike.congr_fun hrK.eq v).symm, hev, map_smul],
      by rw [happ, hrr, hqr, hqv]⟩
    have hlt : part K c (q ∩ r) (hq.inter hr) < part K c q hq := by
      refine lt_of_le_of_ne (fun y hy => ?_) fun he => hn₁ ?_
      · rw [mem_part] at hy ⊢
        refine ⟨hy.1, ?_⟩
        rw [← hy.2, happ, hqq]
      · have h₂ : v ∈ part K c (q ∩ r) (hq.inter hr) := by
          rw [he]
          exact mem_part.mpr ⟨hev, hqv⟩
        have h₃ := (mem_part.mp h₂).2
        rw [happ, hqr, hqv] at h₃
        exact h₃
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hqd] at hlt'
    refine Nat.find_min hQ hlt' ⟨q ∩ r, hq.inter hr, ?_, fun y => by rw [happ, hqt],
      (Submodule.ne_bot_iff _).mpr ⟨_, h₁, hn₂⟩, rfl⟩
    rw [hm]
    exact hqK.mul_left hrK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
