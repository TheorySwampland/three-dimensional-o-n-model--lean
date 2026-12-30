module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Displacement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! The even lattice offset represents addition exactly on vectors
at positive heat time. Those heat times tend strongly to zero
in the physical clock parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

namespace Position

open Recovery.Plane.Cone.Position (offset halfSteps halfSteps_bound halfSteps_add)

variable (b : ℕ → Band)

/-- Implement a physical displacement row by row on the plane ultraproduct. -/
def displacement (U : Ultrafilter ℕ) (t : ℕ → ℝ) (y : ℂ) :
    Ray.Ambient b U →L[ℂ] Ray.Ambient b U :=
  motion b U (offset t y)

theorem displacement_bound {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) (y : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖(1-displacement b U t y)*Ray.smooth b U (Light.Plane.count t s)‖ ≤ 1048576 * ‖y‖ / s :=
  motion_lipschitz b ht hs (norm_nonneg y) (.of_forall fun n i => halfSteps_bound t y n i)

theorem displacement_norm (U : Ultrafilter ℕ) (t : ℕ → ℝ) (y : ℂ) :
    ‖displacement b U t y‖ ≤ 1 :=
  motion_norm b U (offset t y)

theorem displacement_zero (U : Ultrafilter ℕ) (t : ℕ → ℝ) :
    displacement b U t 0 = 1 := by
  have hz : halfSteps t 0 = 0 := by
    funext n i
    have h := halfSteps_bound t 0 n i
    rw [norm_zero,zero_mul] at h
    exact_mod_cast (abs_nonpos_iff.mp h)
  rw [displacement,offset,hz,smul_zero,motion_zero]

/-- The rounding defect vanishes after any fixed positive heat time. -/
theorem displacement_add_heat {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) (y z : ℂ) {s : ℝ} (hs : 0 < s) :
    displacement b U t (y+z)*Ray.smooth b U (Light.Plane.count t s) =
      displacement b U t y * displacement b U t z * Ray.smooth b U (Light.Plane.count t s) := by
  let d := halfSteps t (y+z) - halfSteps t y - halfSteps t z
  let H := Ray.smooth b U (Light.Plane.count t s)
  have hnorm : ‖(1-motion b U ((2 : ℕ) • d))*H‖ ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let C := ε*s/1048576
    have hC : 0 < C := by dsimp [C]; positivity
    have hd : ∀ᶠ n in U, ∀ i, |(d n i : ℝ)| ≤ C * Real.exp (t n) := by
      simpa only [d,Pi.sub_apply] using halfSteps_add ht y z hC
    have hb := motion_lipschitz b ht hs hC.le hd
    rw [zero_add]
    refine hb.trans_eq ?_
    dsimp only [C]
    field_simp [hs.ne']
  have he : (1-motion b U ((2 : ℕ) • d))*H = 0 := norm_le_zero_iff.mp hnorm
  rw [sub_mul,one_mul,sub_eq_zero] at he
  have hadd : offset t (y+z) = (offset t y + offset t z) + (2 : ℕ) • d := by
    simp only [offset,d,smul_sub]
    abel
  change motion b U (offset t (y+z))*H =
    motion b U (offset t y) * motion b U (offset t z) * H
  rw [hadd,motion_add b U (offset t y + offset t z),motion_add b U (offset t y),
    mul_assoc,← he]

theorem displacement_smooth (U : Ultrafilter ℕ) (t : ℕ → ℝ) (y : ℂ) (l : ℕ → ℕ) :
    Commute (displacement b U t y) (Ray.smooth b U l) :=
  motion_smooth b U (offset t y) l

end Position

namespace Ray

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

/-- At zero, the positive heat evolution converges strongly to the identity. -/
theorem time_limit (x : Hilbert b hv ht) :
    Tendsto (fun s : ℝ => time b hv ht ((s:ℂ)*Complex.I) x) (𝓝[>] 0) (𝓝 x) := by
  have hline : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * Complex.I) 0 := by fun_prop
      simpa only [Complex.ofReal_zero,zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using (show (0 : ℝ) < s from hs).le
  have h := (time_continuous b hv ht x 0 (by simp)).tendsto.comp hline
  change Tendsto (fun s : ℝ => time b hv ht ((s:ℂ)*Complex.I) x)
    (𝓝[>] 0) (𝓝 (time b hv ht 0 x)) at h
  simpa only [time_zero,one_apply_eq_self] using h

/-- A vector fixed at every real time is fixed throughout the closed
upper half-plane, in particular at every positive heat time. -/
theorem time_fix {x : Hilbert b hv ht}
    (hx : ∀ s : ℝ, time b hv ht s x = x) {z : ℂ} (hz : 0 ≤ z.im) :
    time b hv ht z x = x := by
  have hp (y : Hilbert b hv ht) :
      ⟪y,time b hv ht z x⟫_ℂ = ⟪y,x⟫_ℂ := by
    have hc : ContinuousOn (fun w => ⟪y,time b hv ht w x⟫_ℂ)
        {w : ℂ | 0 ≤ w.im} :=
      (innerSL ℂ y).continuous.comp_continuousOn (time_continuous b hv ht x)
    have hb (w : ℂ) (hw : 0 ≤ w.im) : ‖⟪y,time b hv ht w x⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ := by
      have hnorm : ‖time b hv ht w x‖ ≤ ‖x‖ :=
        ((time b hv ht w).le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg _) (time_norm b hv ht hw))
      exact (norm_inner_le_norm y _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    exact Light.Sector.upper_unique (g := fun _ => ⟪y,x⟫_ℂ)
      (time_holomorphic b hv ht y x) (differentiableOn_const _) hc continuousOn_const
      hb (fun _ _ => le_rfl) (fun s => congrArg (inner ℂ y) (hx s)) hz
  let d := time b hv ht z x - x
  have hzero : ⟪d,d⟫_ℂ = 0 := by
    change ⟪d,time b hv ht z x - x⟫_ℂ = 0
    rw [inner_sub_right,hp,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end Ray

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone
end
