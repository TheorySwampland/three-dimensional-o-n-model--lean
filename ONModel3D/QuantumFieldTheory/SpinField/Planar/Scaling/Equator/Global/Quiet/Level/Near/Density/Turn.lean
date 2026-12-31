module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Density.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Limit
import Mathlib.Tactic.Positivity

/-! Transport the first moment by the inversion of radius two.
The probe may be signed. The source approximants do not have to
be split again into their reflected halves. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density

open Critical Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Sphere (turned turned_apply turned_at turned_compact turn_ne turn_twice)
open Sphere.Probe (trim trim_compact trim_eventual punctured trim_off Carries joint
  joint_integral joint_limit turned_joint)
open Ward (atField)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ A B : ℝ} {F G : Point 2 → ℝ}
    {X Y Z W : Lp ℝ 2 Q.toMeasure} {f g : RealTest}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem joint_mean (h : Sphere.Probe.joint X Y = Sphere.Probe.joint Z W) : atField X Y = atField Z W := by
  have he (u : ℝ × ℝ → ℝ) (hm : Measurable u) :
      (∫ w, u (X w,Y w) ∂Q.toMeasure) = ∫ w, u (Z w,W w) ∂Q.toMeasure := by
    rw [← joint_integral _ _ hm,← joint_integral _ _ hm,h]
  rw [Ward.ratio,Ward.ratio]
  exact congrArg₂ (· / ·) (he (fun z => z.2 * exp z.1) (by fun_prop))
    (he (fun z => exp z.1) (by fun_prop))

theorem joint_mass (h : Sphere.Probe.joint X Y = Sphere.Probe.joint Z W) :
    (∫ w, exp (X w) ∂Q.toMeasure) = ∫ w, exp (Z w) ∂Q.toMeasure := by
  have he := congrArg (fun μ : Measure (ℝ × ℝ) => ∫ z, exp z.1 ∂μ) h
  exact (joint_integral X Y (F := fun z => exp z.1) (by fun_prop)).symm.trans
    (he.trans (joint_integral Z W (F := fun z => exp z.1) (by fun_prop)))

theorem inverted (hF : ContDiff ℝ ∞ F) (h : Upper (3-Δ) A F)
    (hG : Upper (3-Δ) B G) (he : Sphere.Probe.Carries Δ 0 F G) :
    Series Δ B G (fun n => turned Δ 0 (punctured hF 0 n)) := by
  have h₁ (n x) : turned Δ 0 (punctured hF 0 n) x ∈ Icc 0 (G x) := by
    by_cases hx : x = 0
    · rw [hx,turned_at Δ (trim_compact F 0 n) (trim_off F 0 n)]
      exact ⟨le_rfl,hG.nonneg _⟩
    have hk := turned_apply Δ (f := punctured hF 0 n) (trim_compact F 0 n)
      (trim_off F 0 n) (turn_ne hx)
    have ht := he _ (turn_ne hx)
    rw [turn_twice] at hk ht
    rw [hk,← ht]
    have hh := (rpow_pos_of_pos (Sphere.factor_pos (turn_ne hx)) (Δ-3)).le
    exact ⟨mul_nonneg hh (trim_le (h.nonneg _) n).1,
      mul_le_mul_of_nonneg_left (trim_le (h.nonneg _) n).2 hh⟩
  refine ⟨fun n => ⟨turned_compact Δ (trim_compact F 0 n) (trim_off F 0 n),fun x => (h₁ n x).1⟩,
    fun n x => (h₁ n x).2.trans (hG.le x),?_⟩
  have h₀ : ∀ᵐ x : Point 2, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h₀] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [trim_eventual F (turn_ne hx)] with n hn
  have hk := turned_apply Δ (f := punctured hF 0 n) (trim_compact F 0 n)
    (trim_off F 0 n) (turn_ne hx)
  have ht := he _ (turn_ne hx)
  rw [turn_twice] at hk ht
  rw [hk,show punctured hF 0 n (Sphere.turn 0 x) = F (Sphere.turn 0 x) from hn,ht]

theorem invert (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hF : ContDiff ℝ ∞ F)
    (h : Upper (3-Δ) A F) (hG : Upper (3-Δ) B G) (he : Sphere.Probe.Carries Δ 0 F G)
    (hx : Bulk hu F X) (hz : Bulk hu G Z) (hf : HasCompactSupport ⇑f) (ho : 0 ∉ tsupport ⇑f) :
    atField X (reading hu f) = atField Z (reading hu (turned Δ 0 f)) := by
  refine joint_mean (joint_limit (hx.limit hΔ (puncture hF h))
    (tendsto_const_nhds (x := reading hu f)) (hz.limit hΔ (inverted hF h hG he))
    (tendsto_const_nhds (x := reading hu (turned Δ 0 f))) (fun n => ?_))
  exact turned_joint hu hc (f := punctured hF 0 n) (g := f)
    (trim_compact F 0 n) hf (trim_off F 0 n) ho

theorem invert_eval (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hF : ContDiff ℝ ∞ F)
    (h : Upper (3-Δ) A F) (hG : Upper (3-Δ) B G) (he : Sphere.Probe.Carries Δ 0 F G)
    (hx : Bulk hu F X) (hz : Bulk hu G Z) {φ ψ : Mean.Functional}
    (hφ : Mean.Law hu X φ) (hψ : Mean.Law hu Z ψ)
    (hf : HasCompactSupport ⇑f) (ho : 0 ∉ tsupport ⇑f) :
    Mean.eval φ f = Mean.eval ψ (turned Δ 0 f) := by
  let a := Mean.compact f hf
  let b := Mean.compact (turned Δ 0 f) (turned_compact Δ hf ho)
  change Mean.eval φ a.val = Mean.eval ψ b.val
  rw [Mean.apply φ (Mean.integrable a),Mean.apply ψ (Mean.integrable b)]
  exact (hφ.reads a).trans ((invert hc hΔ hF h hG he hx hz hf ho).trans (hψ.reads b).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density
