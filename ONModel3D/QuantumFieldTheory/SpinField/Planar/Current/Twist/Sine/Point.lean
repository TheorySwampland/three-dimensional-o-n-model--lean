module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Direct

/-! A pointwise bound with a genuine ordinary transverse factor.
The estimate keeps the square of the magnetization on its linear term,
including at coincident sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open Filter StatisticalMechanics Susceptibility.Average NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level)
open Stiffness.Slab (kernel torusKernel fieldKernel)
open Current.Field Trail
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

theorem arm_le (x y : V) : arm R x y ≤ R.moment x 1 * (2 * Imaginary.K R x y) := by
  have h := line_mono R x y (one_le R x)
  rw [map_smul] at h
  have ht := h full
  change line R.base x y (endAt R x (Trail.partition R)) full ≤
    (R.moment x 1 • line R.base x y (Trail.partition R)) full at ht
  rw [ContinuousMap.smul_apply,smul_eq_mul,line_eq] at ht
  rw [arm,div_le_iff₀ (R.Z_pos _)]
  exact ht.trans_eq (by ring)

variable {h : ℝ} {L : Side}

theorem periodic_point (hh : 0 ≤ h) (x : Cube L) :
    periodicSine L h x ≤
      (4 * torusKernel (N := 2) 0 1 betaChi h (project L) x +
        6 * level (N := 2) betaChi (project L) 0 h ^ 2) *
          torusKernel (N := 2) 0 1 betaChi h (project L) x := by
  let S := rotor L hh
  have he : Imaginary.K S x 0 = torusKernel (N := 2) 0 1 betaChi h (project L) x :=
    Stiffness.Slab.kernel_comm x 0
  have ha : 0 ≤ S.moment 0 1 := S.read_nonneg _
  have hs := (second_le S x 0).trans
    (mul_le_mul_of_nonneg_left (arm_le S x 0) (mul_nonneg (by norm_num) ha))
  have hd := direct_le S x 0
  have ht := pair_split hh x 0
  rw [sub_zero] at ht
  rw [he,periodic_magnet,periodic_magnet] at hd hs
  linarith only [ht,hs,hd]

theorem point {h : ℝ} (hh : 0 < h) (x : Site) :
    sine h x ≤
      (4 * fieldKernel (N := 2) betaChi 0 1 h x + 6 * magnet h ^ 2) *
        fieldKernel (N := 2) betaChi 0 1 h x := by
  have hk := Susceptibility.Kernel.tendsto_torus (N := 2) (i := 0) (j := 1)
    (by decide) Threshold.betaChi_pos hh x
  have hm := Susceptibility.Kernel.tendsto_magnetization (N := 2) (i := 0)
    (by decide) Threshold.betaChi_pos hh 0
  exact le_of_tendsto_of_tendsto' (sine_limit hh x)
    (((hk.const_mul 4).add ((hm.pow 2).const_mul 6)).mul hk)
    fun L => periodic_point hh.le (project L x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
