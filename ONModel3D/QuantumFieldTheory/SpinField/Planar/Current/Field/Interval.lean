module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Response
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The second harmonic is strictly positive in the selected field state.
On a field interval where its logarithmic slope is bounded by a power
of the total field work, a doubling of the harmonic forces a positive
lower bound on that work. The length in log field is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Threshold (Side project)
open FixedCenter.Large.Response (gap gap_eq level_pow_le pair)
open scoped Topology

variable {h k C : ℝ} {s : ℕ}

theorem harmonic_limit (hh : 0 < h) :
    Tendsto (fun L : Side => gap betaChi (project L) (N := 2) 0 1 h)
      atTop (𝓝 (harmonic h)) := by
  have ht := Kernel.tendsto_torus (N := 2) (i := 0) (j := 1) (by decide) betaChi_pos hh 0
  refine ((ht.const_mul 2).const_sub 1).congr fun L => ?_
  rw [map_zero, Kernel.torus_eq_pair, gap_eq _ (by decide)]
  simp only [pair, sq]
  rfl

theorem magnet_four_le (hh : 0 < h) : magnet h ^ 4 ≤ harmonic h :=
  le_of_tendsto_of_tendsto'
    ((Kernel.tendsto_magnetization (N := 2) (i := 0) (by decide) betaChi_pos hh 0).pow 4)
    (harmonic_limit hh) (fun L => level_pow_le (project L) betaChi_pos.le hh.le (by decide))

theorem harmonic_pos (hh : 0 < h) : 0 < harmonic h :=
  (pow_pos (magnet_pos hh) 4).trans_le (magnet_four_le hh)

/-- Work per box of radius s in the full homogeneous state. -/
def work (s : ℕ) (h : ℝ) : ℝ := h * magnet h * (s : ℝ)^3

theorem work_pos (hs : 1 ≤ s) (hh : 0 < h) : 0 < work s h := by
  have hm := magnet_pos hh
  unfold work
  positivity

theorem work_mono (s : ℕ) (hk : 0 < k) (hkh : k ≤ h) : work s k ≤ work s h :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul hkh (magnet_mono hk hkh) (magnet_pos hk).le (hk.trans_le hkh).le)
    (by positivity)

/-- The local estimate is required only in the region of small box work. -/
def Slope (s : ℕ) (h C : ℝ) : Prop :=
  ∃ d : ℝ, HasDerivAt (fun v => Real.log (harmonic v)) d h ∧
    h * d ≤ C * work s h ^ (1 / 8 : ℝ)

theorem log_increase (hC : 0 < C) (hk : 0 < k) (hkh : k ≤ h)
    (hd : ∀ v ∈ Set.Icc k h, Slope s v C) :
    Real.log (harmonic h) - Real.log (harmonic k) ≤
      8 * C * work s h ^ (1 / 8 : ℝ) := by
  let D := C * (magnet h * (s : ℝ)^3) ^ (1 / 8 : ℝ)
  have hh := hk.trans_le hkh
  have hm := magnet_pos hh
  have hD : 0 ≤ D := by unfold D; positivity
  let F (v : ℝ) := Real.log (harmonic v) - 8 * D * v ^ (1 / 8 : ℝ)
  have hF (v : ℝ) (hv : v ∈ Set.Icc k h) :
      DifferentiableAt ℝ F v ∧ deriv F v ≤ 0 := by
    have hv₀ := hk.trans_le hv.1
    obtain ⟨d,hd',hle⟩ := hd v hv
    have hder : HasDerivAt F (d - D * (v ^ (1 / 8 : ℝ) / v)) v := by
      refine (hd'.sub ((Real.hasDerivAt_rpow_const (p := (1/8 : ℝ))
        (Or.inl hv₀.ne')).const_mul (8 * D))).congr_deriv ?_
      rw [Real.rpow_sub_one hv₀.ne']
      ring
    refine ⟨hder.differentiableAt, hder.deriv.trans_le (sub_nonpos.mpr ?_)⟩
    rw [← mul_div_assoc, le_div_iff₀' hv₀]
    have hvm := magnet_pos hv₀
    have ht : work s v ≤ v * (magnet h * (s : ℝ)^3) := by
      rw [work, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (magnet_mono hv₀ hv.2) (by positivity)) hv₀.le
    refine hle.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by unfold work; positivity) ht (by norm_num : (0 : ℝ) ≤ 1/8))
      hC.le).trans_eq ?_)
    rw [Real.mul_rpow hv₀.le (by positivity)]
    unfold D
    ring
  have ha : AntitoneOn F (Set.Icc k h) :=
    antitoneOn_of_deriv_nonpos (convex_Icc k h)
      (fun v hv => (hF v hv).1.continuousAt.continuousWithinAt)
      (fun v hv => (hF v (interior_subset hv)).1.differentiableWithinAt)
      fun v hv => (hF v (interior_subset hv)).2
  have hle := ha (Set.left_mem_Icc.mpr hkh) (Set.right_mem_Icc.mpr hkh) hkh
  have hzero : 0 ≤ 8 * D * k ^ (1 / 8 : ℝ) := by positivity
  calc
    _ ≤ 8 * D * h ^ (1 / 8 : ℝ) := by unfold F at hle; linarith only [hle,hzero]
    _ = _ := by
      rw [work, mul_assoc h, Real.mul_rpow hh.le (by positivity)]
      unfold D
      ring

/-- A field doubling of the second harmonic excludes arbitrarily small
work. The same numerical bound applies to every radius. -/
theorem work_lower (hs : 1 ≤ s) (hC : 0 < C) (hk : 0 < k) (hkh : k ≤ h)
    (hgap : 2 * harmonic k ≤ harmonic h)
    (hd : ∀ v ∈ Set.Icc k h, work s v ≤ 1 → Slope s v C) :
    min 1 ((Real.log 2 / (8*C))^8) ≤ work s h := by
  rcases le_total 1 (work s h) with hlarge|hsmall
  · exact (min_le_left ..).trans hlarge
  have hlog := Real.log_le_log (mul_pos (by norm_num) (harmonic_pos hk)) hgap
  rw [Real.log_mul (by norm_num) (harmonic_pos hk).ne'] at hlog
  have hu := log_increase hC hk hkh (fun v hv =>
    hd v hv ((work_mono s (hk.trans_le hv.1) hv.2).trans hsmall))
  have hl : Real.log 2 / (8*C) ≤ work s h ^ (1 / 8 : ℝ) :=
    (div_le_iff₀' (by positivity)).mpr (by linarith only [hlog,hu])
  have hp := Real.log_pos one_lt_two
  refine (min_le_right ..).trans
    ((pow_le_pow_left₀ (by positivity) hl 8).trans_eq ?_)
  rw [← Real.rpow_mul_natCast (work_pos hs (hk.trans_le hkh)).le]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
