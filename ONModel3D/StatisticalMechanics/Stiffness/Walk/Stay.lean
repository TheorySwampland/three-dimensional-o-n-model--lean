module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Step
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The environment along one stay. The two coordinates at the current site turn,
all other coordinates are fixed, and the time left at the site decreases at
unit speed. The weight of a stay and the weight of the following jumps are the
marked function of the first colour and its derivative,
continuity/road.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Set
open Color
open Mark (Axes)
open Local (p_swirl q_swirl amplitude_swirlAt)
open Directional (adjacent)
open scoped ENNReal InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {x y : Site} {θ : ℝ} {η : SpinConfiguration N}

theorem amplitude_nonneg' (v : SpinSpace N) (η : SpinConfiguration N) (x : Site) :
    0 ≤ amplitude v η x := abs_nonneg _

theorem coordinate_of_covered (h : η ∈ covered E) (x : Site) :
    ⟪E.p, (η x).val⟫_ℝ = amplitude E.p η x ∧ ⟪E.q, (η x).val⟫_ℝ = amplitude E.q η x :=
  ⟨(abs_of_nonneg (h x).1).symm, (abs_of_nonneg (h x).2).symm⟩

/-- The first colour along a stay. -/
theorem amplitude_p_forward (h : η ∈ covered E)
    (h0 : 0 ≤ amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ) :
    amplitude E.p (swirlAt E x θ η) = Function.update (amplitude E.p η) x
      (amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ) := by
  rw [amplitude_swirlAt, p_swirl, (coordinate_of_covered h x).1, (coordinate_of_covered h x).2,
    abs_of_nonneg h0]

/-- The second colour along a stay. -/
theorem amplitude_q_forward (h : η ∈ covered E)
    (h0 : 0 ≤ amplitude E.p η x * Real.sin θ + amplitude E.q η x * Real.cos θ) :
    amplitude E.q (swirlAt E x θ η) = Function.update (amplitude E.q η) x
      (amplitude E.p η x * Real.sin θ + amplitude E.q η x * Real.cos θ) := by
  rw [amplitude_swirlAt, q_swirl, (coordinate_of_covered h x).1, (coordinate_of_covered h x).2,
    abs_of_nonneg h0]

theorem swirlAt_covered (h : η ∈ covered E)
    (hp : 0 ≤ amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ)
    (hq : 0 ≤ amplitude E.p η x * Real.sin θ + amplitude E.q η x * Real.cos θ) :
    swirlAt E x θ η ∈ covered E := by
  intro y
  by_cases hy : y = x
  · subst hy
    rw [swirlAt_self, p_swirl, q_swirl, (coordinate_of_covered h y).1,
      (coordinate_of_covered h y).2]
    exact ⟨hp, hq⟩
  · rw [swirlAt_of_ne hy]
    exact h y

theorem cos_pos_of_quarter (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

theorem sin_nonneg_of_quarter (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos, hθ.2])

/-- The time left at a site. -/
def rest (E : Axes N) (x : Site) (η : SpinConfiguration N) : ℝ :=
  Real.arctan (amplitude E.p η x / amplitude E.q η x)

theorem rest_mem (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    rest E x η ∈ Icc 0 (Real.pi / 2) :=
  ⟨Real.arctan_nonneg.mpr (div_nonneg (amplitude_nonneg' _ _ _) (amplitude_nonneg' _ _ _)),
    (Real.arctan_lt_pi_div_two _).le⟩

theorem measurable_rest (E : Axes N) (x : Site) : Measurable (rest E x) :=
  Real.measurable_arctan.comp ((measurable_height_abs E.p x).div (measurable_height_abs E.q x))

/-- The time left at the current site decreases at unit speed. -/
theorem rest_forward (h : η ∈ covered E) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (ha : η ∈ ahead E x θ) :
    rest E x (swirlAt E x θ η) = rest E x η - θ := by
  obtain ⟨hp, hq, hd⟩ := ha
  set a := amplitude E.p η x with hadef
  set b := amplitude E.q η x with hbdef
  have hc := cos_pos_of_quarter hθ
  have hs := sin_nonneg_of_quarter hθ
  have hq' : 0 < a * Real.sin θ + b * Real.cos θ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp.le hs) (mul_pos hq hc)
  rw [rest, amplitude_p_forward h hd.le, amplitude_q_forward h hq'.le, Function.update_self,
    Function.update_self, rest, ← hadef, ← hbdef]
  have hlt : θ < Real.arctan (a / b) := (sub_pos_iff hq hθ).mp hd
  have hT := Real.arctan_lt_pi_div_two (a / b)
  have hu : Real.arctan (a / b) - θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [hθ.1]⟩
  rw [← Real.arctan_tan hu.1 hu.2]
  refine congrArg Real.arctan ?_
  have hcT := Real.cos_arctan_pos (a / b)
  have hsT : Real.sin (Real.arctan (a / b)) = a / b * Real.cos (Real.arctan (a / b)) := by
    have := Real.tan_arctan (a / b)
    rwa [Real.tan_eq_sin_div_cos, div_eq_iff hcT.ne'] at this
  have hcu := Real.cos_pos_of_mem_Ioo hu
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hq'.ne' hcu.ne', Real.sin_sub, Real.cos_sub, hsT]
  field_simp
  ring

theorem rest_forward_ne (hy : y ≠ x) (E : Axes N) (θ : ℝ) (η : SpinConfiguration N) :
    rest E y (swirlAt E x θ η) = rest E y η := by
  simp only [rest, amplitude, swirlAt_of_ne hy]

/-- The probability that the path has not left the site when the angle has grown by θ. -/
theorem density_mul_magnet (hβ : 0 ≤ β) (h : η ∈ covered E) (ha : η ∈ ahead E x θ) :
    density β E x θ η * ENNReal.ofReal (magnet β 0 (amplitude E.p (swirlAt E x θ η)) x) =
      ENNReal.ofReal (climb β (amplitude E.p η) x
        (amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ) /
          magnet β 0 (amplitude E.p η) x) := by
  have hn := amplitude_nonneg' E.p η
  rw [density, indicator_of_mem ha, amplitude_p_forward h ha.2.2.le, ← ENNReal.ofReal_mul
    (div_nonneg (tilt_pos _ _ _ _).le (magnet_nonneg hβ le_rfl hn x)),
    climb_eq hβ hn x ha.2.2.le]
  exact congrArg ENNReal.ofReal (by ring)

/-- The rate of leaving the site when the angle has grown by θ. -/
theorem density_mul_toss (hβ : 0 ≤ β) (h : η ∈ covered E) (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (ha : η ∈ ahead E x θ) :
    density β E x θ η * ∑ y ∈ adjacent x, toss β E x y (swirlAt E x θ η) =
      ENNReal.ofReal ((amplitude E.q η x * Real.cos θ + amplitude E.p η x * Real.sin θ) *
        (tilt β (amplitude E.p η) x
          (amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ) *
            pressure β (Function.update (amplitude E.p η) x
              (amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ)) x /
                magnet β 0 (amplitude E.p η) x)) := by
  have hn := amplitude_nonneg' E.p η
  have hq' : 0 ≤ amplitude E.p η x * Real.sin θ + amplitude E.q η x * Real.cos θ :=
    add_nonneg (mul_nonneg (hn x) (sin_nonneg_of_quarter hθ))
      (mul_nonneg ha.2.1.le (cos_pos_of_quarter hθ).le)
  have hu := update_nonneg (x := x) hn ha.2.2.le
  have hs : ∑ y ∈ adjacent x, toss β E x y (swirlAt E x θ η) =
      ENNReal.ofReal ((amplitude E.p η x * Real.sin θ + amplitude E.q η x * Real.cos θ) *
        pressure β (Function.update (amplitude E.p η) x
          (amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ)) x) := by
    simp only [toss]
    rw [amplitude_p_forward h ha.2.2.le, amplitude_q_forward h hq', Function.update_self,
      ← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg hβ (mul_nonneg hq'
        (height_nonneg hβ le_rfl hu y)), pressure, Finset.mul_sum, Finset.mul_sum]
    exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun y _ => by ring)
  rw [hs, density, indicator_of_mem ha, ← ENNReal.ofReal_mul
    (div_nonneg (tilt_pos _ _ _ _).le (magnet_nonneg hβ le_rfl hn x))]
  exact congrArg ENNReal.ofReal (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
