module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Bump

/-! The rounded pair remembers its continuum separation and its distance from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open QFTInfra.Foundation (Point)
open Heat.Kernel (mesh index)
open Infrared.Correlation (interior)
open Infrared.Correlation renaming outer → exterior

variable {u : ℕ → ℕ} {s : ℝ} {v w : Point 2}

structure Shell (s : ℝ) (n : ℕ) (a b : Site) : Prop where
  left : ‖a‖ ∈ Set.Icc (10*s*n) (20*s*n)
  right : ‖b‖ ∈ Set.Icc (10*s*n) (20*s*n)
  gap : 3*s*n ≤ ‖a-b‖

def site (hn : 0 < n) (r : Spacing) (v : Point 2) :=
  Collision.cell (mesh (reciprocal n hn) r) v

theorem position_difference (a : Spacing) (x y : Site) :
    position a (x-y) = position a x - position a y := by
  funext i
  simp only [position,Pi.sub_apply,Int.cast_sub,mul_sub]

theorem location (h : StrictMono u) (hu : ∀ i, 0 < u i) (r : Spacing) (v : Point 2) :
    Tendsto (fun i => (u i:ℝ)⁻¹ * ‖site (hu i) r v‖) atTop (𝓝 (r.val * ‖v‖)) := by
  have ht := Heat.Kernel.tendsto_position (vanishing_reciprocal h hu) r
    (tendsto_const_nhds (x := v))
  rw [← Real.norm_of_nonneg r.property.le,← norm_smul]
  exact ht.norm.congr fun i => norm_sample_site _ _

theorem difference (h : StrictMono u) (hu : ∀ i, 0 < u i) (r : Spacing) (v w : Point 2) :
    Tendsto (fun i => (u i:ℝ)⁻¹ * ‖site (hu i) r v - site (hu i) r w‖)
      atTop (𝓝 (r.val * ‖v-w‖)) := by
  have ht (x : Point 2) := Heat.Kernel.tendsto_position (vanishing_reciprocal h hu) r
    (tendsto_const_nhds (x := x))
  rw [← Real.norm_of_nonneg r.property.le,← norm_smul,smul_sub]
  refine ((ht v).sub (ht w)).norm.congr fun i => ?_
  rw [← position_difference]
  exact norm_sample_site _ _

private theorem shell_leg (h : StrictMono u) (hu : ∀ i, 0 < u i) (s : Spacing)
    (hv : ‖v‖ ∈ Set.Ioo (10:ℝ) 20) :
    ∀ᶠ i in atTop, ‖site (hu i) s v‖ ∈ Set.Icc (10*s.val*u i) (20*s.val*u i) := by
  have ht := location h hu s v
  filter_upwards [ht.eventually_const_le (mul_lt_mul_of_pos_left hv.1 s.property),
    ht.eventually_le_const (mul_lt_mul_of_pos_left hv.2 s.property)] with i hl hh
  have hi : 0 < (u i:ℝ) := Nat.cast_pos.mpr (hu i)
  rw [le_inv_mul_iff₀ hi] at hl
  rw [inv_mul_le_iff₀ hi] at hh
  exact ⟨by linarith only [hl],by linarith only [hh]⟩

theorem shell (h : StrictMono u) (hu : ∀ i, 0 < u i) (s : Spacing)
    (hv : v ∈ tsupport ⇑exterior.1) (hw : w ∈ tsupport ⇑exterior.2) :
    ∀ᶠ i in atTop, Shell s.val (u i) (site (hu i) s v) (site (hu i) s w) := by
  obtain ⟨hv₁,hv₂⟩ := Infrared.Correlation.bump_range (by norm_num : (0:ℝ) ≤ 12) hv
  obtain ⟨hw₁,hw₂⟩ := Infrared.Correlation.bump_range (by norm_num : (0:ℝ) ≤ 16) hw
  have hd := norm_le_norm_sub_add w v
  rw [norm_sub_rev] at hd
  have hg : 3 < ‖v-w‖ := by linarith only [hd,hv₂,hw₁]
  filter_upwards [shell_leg h hu s (v := v) ⟨by linarith,by linarith⟩,
    shell_leg h hu s (v := w) ⟨by linarith,by linarith⟩,
    (difference h hu s v w).eventually_const_le (mul_lt_mul_of_pos_left hg s.property)]
    with i hi hj hh
  rw [le_inv_mul_iff₀ (Nat.cast_pos.mpr (hu i))] at hh
  exact ⟨hi,hj,by linarith only [hh]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
