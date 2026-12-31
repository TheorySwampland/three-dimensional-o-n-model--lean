module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Density.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Joint law at a dilated density. Applying this transport to
the source itself yields equality of partition functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density

open Critical Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Sphere.Probe (trim trim_compact trim_eventual punctured joint joint_limit)
open Stress.Multiple.Expansion.Window (placeTest placeTest_compact placeTest_image)
open Strong (dilated dilated_upper)
open Ward (atField)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ A s : ℝ} {F : Point 2 → ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure} {f g : RealTest}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem place_apply (Δ : ℝ) (hs : 0 < s) (f : RealTest) (x : Point 2) :
    placeTest Δ ⟨s,hs⟩ 0 f x = s^(Δ-3) * f (s⁻¹ • x) := by
  have h := placeTest_image Δ ⟨s,hs⟩ 0 f (s⁻¹ • x)
  rwa [smul_inv_smul₀ hs.ne',add_zero] at h

theorem place_joint (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ) (hs : 0 < s)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Sphere.Probe.joint (reading hu f) (reading hu g) =
      Sphere.Probe.joint (reading hu (placeTest Δ ⟨s,hs⟩ 0 f)) (reading hu (placeTest Δ ⟨s,hs⟩ 0 g)) := by
  refine similarity hu hc (M := 1) (by simp) hs 0 hf hg (fun x => ?_) (fun x => ?_)
  · rw [Matrix.one_mulVec,placeTest_image]
  rw [Matrix.one_mulVec,placeTest_image]

theorem scaled (hs : 0 < s) (hΔ : Δ ≤ 3) (hA : 0 ≤ A)
    (hF : ContDiff ℝ ∞ F) (h : Upper (3-Δ) A F) :
    Series Δ ((max s s⁻¹)^(3-Δ) * A) (dilated Δ s F)
      (fun n => placeTest Δ ⟨s,hs⟩ 0 (punctured hF 0 n)) := by
  have hp := puncture hF h
  have he := dilated_upper hs hΔ hA h
  refine ⟨fun n => ⟨placeTest_compact _ _ _ (trim_compact F 0 n),fun x => ?_⟩,
    fun n x => ?_,?_⟩
  · rw [place_apply]
    exact mul_nonneg (rpow_pos_of_pos hs _).le ((hp.window n).2 _)
  · rw [place_apply]
    exact (mul_le_mul_of_nonneg_left (trim_le (h.nonneg _) n).2
      (rpow_pos_of_pos hs (Δ-3)).le).trans (he.le x)
  have h₀ : ∀ᵐ x : Point 2, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h₀] with x hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [trim_eventual F (a := 0) (smul_ne_zero (inv_ne_zero hs.ne') hx)] with n hn
  rw [place_apply,dilated,show punctured hF 0 n (s⁻¹ • x) = F (s⁻¹ • x) from hn]

theorem mass_eq (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hs : 0 < s) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (hF : ContDiff ℝ ∞ F) (h : Upper (3-Δ) A F)
    (hx : Bulk hu F X) (hy : Bulk hu (dilated Δ s F) Y) :
    (∫ w, exp (X w) ∂Q.toMeasure) = ∫ w, exp (Y w) ∂Q.toMeasure := by
  have hl := hx.limit hΔ (puncture hF h)
  have hm := hy.limit hΔ (scaled hs (by linarith only [hΔ.2]) hA hF h)
  exact joint_mass (joint_limit hl hl hm hm (fun n => place_joint hu hc hs
    (trim_compact F 0 n) (trim_compact F 0 n)))

theorem placed_mean (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hs : 0 < s) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (hF : ContDiff ℝ ∞ F) (h : Upper (3-Δ) A F)
    (hx : Bulk hu F X) (hy : Bulk hu (dilated Δ s F) Y)
    (hf : HasCompactSupport ⇑f) :
    atField X (reading hu f) = atField Y (reading hu (placeTest Δ ⟨s,hs⟩ 0 f)) := by
  have hl := hx.limit hΔ (puncture hF h)
  have hm := hy.limit hΔ (scaled hs (by linarith only [hΔ.2]) hA hF h)
  exact joint_mean (joint_limit hl tendsto_const_nhds hm tendsto_const_nhds
    (fun n => place_joint hu hc hs (trim_compact F 0 n) hf))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density
