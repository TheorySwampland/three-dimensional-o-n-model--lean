module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cutoff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Cut-off tests of a current with one time and two space components. The
cut-offs at two radii differ by a gradient and by tests far from the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set
open scoped Topology ContDiff

variable {r s : ℝ}

instance : Zero Test := ⟨⟨fun _ => 0,contDiff_const,HasCompactSupport.zero⟩⟩

/-- The coordinate directions of time and space. -/
def arrow (k : Fin 3) : ℝ × ℂ := ![(1,0),(0,1),(0,Complex.I)] k

/-- The gradient of a test. -/
def gradient (φ : Test) (k : Fin 3) : Test where
  toFun p := fderiv ℝ φ.toFun p (arrow k)
  smooth := (φ.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  compact := φ.compact.fderiv_apply (𝕜 := ℝ) (arrow k)

/-- A product of a time profile and a plane profile. -/
def Test.prod (f : ℝ → ℝ) (g : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) : Test where
  toFun p := f p.1 * g p.2
  smooth := (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  compact := HasCompactSupport.of_support_subset_isCompact (cf.isCompact.prod cg.isCompact)
    fun _ hp => ⟨subset_tsupport f (left_ne_zero_of_mul hp),subset_tsupport g (right_ne_zero_of_mul hp)⟩

/-- The cut-off of the time component at radius r. -/
def window (r : ℝ) (hr : 0 < r) : Fin 3 → Test :=
  ![.prod (pulseAt r) (plateAt r) (pulseAt_smooth r) (plateAt_smooth r)
    (pulseAt_compact hr) (plateAt_compact hr),0,0]

theorem window_support (hr : 0 < r) (k : Fin 3) (p : ℝ × ℂ) (h : (window r hr k).toFun p ≠ 0) :
    |p.1| ≤ r/8 ∧ ‖p.2‖ ≤ 5*r := by
  fin_cases k
  · change pulseAt r p.1 * plateAt r p.2 ≠ 0 at h
    constructor
    · by_contra hn
      exact h (by rw [pulseAt_zero hr (not_le.mp hn).le,zero_mul])
    · by_contra hn
      exact h (by rw [plateAt_zero hr (not_le.mp hn).le,mul_zero])
  · exact absurd rfl h
  · exact absurd rfl h

private theorem plate_flat (hs : 0 < s) {y : ℂ} (hy : ‖y‖ < 4*s) : fderiv ℝ (plateAt s) y = 0 := by
  have he : plateAt s =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact plateAt_one hs (le_of_lt hz)
  rw [he.fderiv_eq,fderiv_fun_const]
  rfl

theorem window_split (hr : 0 < r) (hrs : r ≤ s) : ∃ (φ : Test) (l : Fin 3 → Test),
    (∀ k p, (window r hr k).toFun p =
      (gradient φ k).toFun p + (window s (hr.trans_le hrs) k).toFun p + (l k).toFun p) ∧
    ∀ k p, (l k).toFun p ≠ 0 → ∃ u, r ≤ u ∧ 4*u ≤ ‖p.2‖ ∧ |p.1| ≤ u/8 := by
  have hs := hr.trans_le hrs
  have hramp : HasCompactSupport (ramp r s) :=
    HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (s/8)) fun t ht => by
      refine ramp_zero hr hrs ?_
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,not_le] at ht
      exact ht.le
  let φ := Test.prod (ramp r s) (plateAt s) (ramp_smooth hr hs) (plateAt_smooth s) hramp (plateAt_compact hs)
  let l₀ := Test.prod (pulseAt r) (fun y => plateAt r y - plateAt s y) (pulseAt_smooth r)
    ((plateAt_smooth r).sub (plateAt_smooth s)) (pulseAt_compact hr)
    ((plateAt_compact hr).sub (plateAt_compact hs))
  have hd (p : ℝ × ℂ) (k : Fin 3) : (gradient φ k).toFun p =
      ramp r s p.1 * fderiv ℝ (plateAt s) p.2 (arrow k).2 +
        (pulseAt r p.1 - pulseAt s p.1) * (arrow k).1 * plateAt s p.2 := by
    have h₁ : HasFDerivAt (fun p : ℝ × ℂ => ramp r s p.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (pulseAt r p.1 - pulseAt s p.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℂ)) p :=
      (ramp_deriv hr hs p.1).hasFDerivAt.comp p hasFDerivAt_fst
    have h₂ : HasFDerivAt (fun p : ℝ × ℂ => plateAt s p.2)
        ((fderiv ℝ (plateAt s) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      ((plateAt_smooth s).differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
    change fderiv ℝ (fun p : ℝ × ℂ => ramp r s p.1 * plateAt s p.2) p (arrow k) = _
    have h₃ : HasFDerivAt (fun p : ℝ × ℂ => ramp r s p.1 * plateAt s p.2) _ p := h₁.mul h₂
    rw [h₃.fderiv]
    simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
    ring
  let neg (k : Fin 3) : Test := ⟨fun p => -(gradient φ k).toFun p,(gradient φ k).smooth.neg,
    (gradient φ k).compact.neg⟩
  refine ⟨φ,![l₀,neg 1,neg 2],fun k p => ?_,fun k p h => ?_⟩
  · fin_cases k
    · change pulseAt r p.1 * plateAt r p.2 = (gradient φ 0).toFun p + pulseAt s p.1 * plateAt s p.2 +
        pulseAt r p.1 * (plateAt r p.2 - plateAt s p.2)
      rw [hd]
      change _ = ramp r s p.1 * fderiv ℝ (plateAt s) p.2 0 + _ * 1 * _ + _ + _
      rw [map_zero]
      ring
    · change (0:ℝ) = (gradient φ 1).toFun p + 0 + -(gradient φ 1).toFun p
      ring
    · change (0:ℝ) = (gradient φ 2).toFun p + 0 + -(gradient φ 2).toFun p
      ring
  · have hneg (k : Fin 3) (hk : (arrow k).1 = 0) (h : -(gradient φ k).toFun p ≠ 0) :
        ∃ u, r ≤ u ∧ 4*u ≤ ‖p.2‖ ∧ |p.1| ≤ u/8 := by
      rw [hd,hk,mul_zero,zero_mul,add_zero] at h
      have h₁ : |p.1| < s/8 := by
        by_contra hn
        exact h (by rw [ramp_zero hr hrs (not_lt.mp hn),zero_mul,neg_zero])
      have h₂ : 4*s ≤ ‖p.2‖ := by
        by_contra hn
        exact h (by rw [plate_flat hs (not_le.mp hn)]; simp)
      exact ⟨s,hrs,h₂,h₁.le⟩
    fin_cases k
    · change pulseAt r p.1 * (plateAt r p.2 - plateAt s p.2) ≠ 0 at h
      have h₁ : |p.1| < r/8 := by
        by_contra hn
        exact h (by rw [pulseAt_zero hr (not_lt.mp hn),zero_mul])
      have h₂ : 4*r ≤ ‖p.2‖ := by
        by_contra hn
        have hn' := (not_le.mp hn).le
        exact h (by rw [plateAt_one hr hn',plateAt_one hs (hn'.trans (by linarith)),sub_self,mul_zero])
      exact ⟨r,le_rfl,h₂,h₁.le⟩
    · exact hneg 1 rfl h
    · exact hneg 2 rfl h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
