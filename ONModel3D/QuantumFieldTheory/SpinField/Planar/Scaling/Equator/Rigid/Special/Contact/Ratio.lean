module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Unit

/-! Bound the actual near and far ratios by fixed physical ratios.
Magnetic normalization is paid separately at the inner scale and
the fixed separation scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Filter Stress.Fixed.Construction
open Thermal.Dose.Transport (magnet magnet_pos)
open Selection.Speed (spacing)
open Peak.Wall (initial terminal)
open Response (mesh)

variable {ν : Mesh.Grid.Law} {g T E Y : ℝ}

theorem ratios (hν : IsFreeBoundaryState betaChi ν)
    (b : Rates) (hg : 0 < g) :
    ∃ Z > (0:ℝ), ∀ T > (0:ℝ), ∃ W > (0:ℝ), ∀ᶠ t in atTop,
      let a := spacing t
      let z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).val
      let m := initial T⁻¹ t
      let h := initial (g/16) t
      let l := initial (64/g) t
      let R := initial T t
      ∀ (n : ℕ) {E Y : ℝ}, 0 ≤ E → 0 ≤ Y →
        z^n * budget b n E Y (1/g) (a.val*(64*R:ℕ)) (a.val*l) ((l:ℝ)/R) (4096*m/h)
          (magnet ν h) (magnet ν m) ≤
        budget b n E Y (1/g) (64*T) (64/g) ((256/g)/T) ((262144/g)/T) Z W := by
  obtain ⟨Z,hZ,hz⟩ := fraction_unit hν (by positivity : 0 < g/16)
  refine ⟨Z,hZ,?_⟩
  intro T hT
  obtain ⟨W,hW,hw⟩ := fraction_unit hν (inv_pos.mpr hT)
  refine ⟨W,hW,?_⟩
  filter_upwards [hz,hw,fraction_bounds (inv_pos.mpr hT),
    fraction_bounds (by positivity : 0 < g/16),fraction_bounds (by positivity : 0 < 64/g),
    fraction_bounds hT] with t h₁ h₂ hm hh hl hR
  intro a z m h l R n E Y hE hY
  have ha : 0 < a.val := a.property
  have hs : 0 < z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).property
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hR.1)
  have h₀ : 0 < h := lt_of_lt_of_le (by decide : 0 < 2) hh.1
  have hh₀ : 0 < (h:ℝ) := Nat.cast_pos.mpr h₀
  have hv := magnet_pos hν h₀
  have hu := magnet_pos hν (lt_of_lt_of_le (by decide : 0 < 2) hm.1)
  rw [budget_scale]
  refine budget_mono b n hE hY (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (mul_nonneg hs.le hv.le) (mul_nonneg hs.le hu.le)
    ?_ hl.2.2 ?_ ?_ h₁ h₂
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hR.2.2 (by norm_num)
  · have hd : (l:ℝ)/R = (a.val*l)/(a.val*R) := (mul_div_mul_left _ _ ha.ne').symm
    rw [hd]
    refine (div_le_div₀ (by positivity) hl.2.2 (by positivity) hR.2.1).trans_eq ?_
    ring
  · have hd : (4096:ℝ)*m/h = (4096*(a.val*m))/(a.val*h) := by field_simp
    rw [hd]
    refine (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hm.2.2 (by norm_num : (0:ℝ) ≤ 4096))
      (by positivity) hh.2.1).trans_eq ?_
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
