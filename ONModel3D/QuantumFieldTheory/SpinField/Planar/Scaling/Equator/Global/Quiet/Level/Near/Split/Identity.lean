module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Split.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Remove both outer terms simultaneously. In the difference
of the physical generators they leave the two inner readings with
opposite signs, each evaluated in its own background. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Radial (Regular)
open Mean (Functional)
open Sphere (turn factor turned)
open scoped Topology

variable {d Δ U A : ℝ} {f : ℝ → ℝ} {x : Point 2}

theorem axis_turn (hx : x ≠ 0) : axis (Sphere.turn 0 x) = -axis x := by
  rw [← Radial.z_axis,← Radial.z_axis,zero_radius hx,Radial.z_flip (Collision.radius_pos hx)]

theorem carries (Δ U : ℝ) (f : ℝ → ℝ) :
    Sphere.Probe.Carries Δ 0 (radial (3-Δ) U f) (radial (3-Δ) U (reverse f)) := by
  intro x hx
  have h := Sphere.Probe.carries_weight Δ 0 x hx
  rw [radial,radial,source,source,Function.comp_apply,Function.comp_apply,reverse,
    axis_turn hx,neg_neg,← h]
  ring

theorem subtract (d U : ℝ) (hf : Regular f) (hx : x ≠ 0) :
    Radial.density d U f x - outside d U f x -
      incoming d (outside d U (reverse f)) x = inside d U f x := by
  have hr := Collision.radius_pos hx
  have hh : incoming d (outside d U (reverse f)) x =
      U * Radial.factor d (radius x)/4 * (edge (-Radial.z (radius x)) *
        coefficient d (reverse f) (4/radius x)) := by
    rw [incoming,outside,axis_turn hx,zero_radius hx,Radial.z_axis]
    change factor 0 x^d * (U*Sphere.weight d (Sphere.turn 0 x)/4 * _) =
      U * Radial.factor d (radius x)/4 * _
    rw [show Radial.factor d (radius x) = Sphere.weight d x from rfl,
      ← Sphere.weight_turn d hx]
    ring
  rw [hh,Radial.density,term_eq,outside,inside,← edge_radial hr d U hf,
    ← Radial.z_axis,show Sphere.weight d x = Radial.factor d (radius x) from rfl]
  linear_combination -(U * Radial.factor d (radius x) / 4 * coefficient d f (radius x)) *
    edge_complement (Radial.z (radius x))

theorem inside_ae (d U : ℝ) (hf : Regular f) :
    (fun x => Radial.density d U f x - outside d U f x -
      incoming d (outside d U (reverse f)) x) =ᵐ[volume] inside d U f := by
  have h : ∀ᵐ x : Point 2, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h] with x hx
  exact subtract d U hf hx

theorem inside_integrable (hd : d ∈ Ioc (3/2:ℝ) 3) (hU : 0 < U) (hf : Regular f) :
    Integrable (inside d U f) :=
  (((hf.finite hd hU).density.sub (covers hd hU hf).1).sub
    (covers hd hU hf.reverse).2.1).congr (inside_ae d U hf)

theorem inside_value (hd : d ∈ Ioc (3/2:ℝ) 3) (hU : 0 < U) (hf : Regular f)
    (φ : Functional) :
    Mean.eval φ (inside d U f) = Mean.eval φ (Radial.density d U f) -
      Mean.eval φ (outside d U f) - Mean.eval φ (incoming d (outside d U (reverse f))) := by
  have h₁ := (hf.finite hd hU).density
  have h₂ := (covers hd hU hf).1
  have h₃ := (covers hd hU hf.reverse).2.1
  have h₄ := inside_integrable hd hU hf
  rw [← Mean.sub φ h₁ h₂]
  have hh : Integrable (fun x => Radial.density d U f x - outside d U f x) := h₁.sub h₂
  rw [← Mean.sub φ hh h₃,Mean.apply φ h₄]
  erw [Mean.apply φ (hh.sub h₃)]
  exact congrArg φ ((Integrable.toL1_eq_toL1_iff _ _ h₄ _).mpr (inside_ae d U hf).symm)

variable {Q : FieldLaw 2} {c : ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {φ ψ : Functional}

theorem exchange (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hU : 0 < U) (hf : Regular f)
    (h : Upper (3-Δ) A (radial (3-Δ) U f))
    (h' : Upper (3-Δ) A (radial (3-Δ) U (reverse f)))
    (hx : Density.Bulk hu (radial (3-Δ) U f) X)
    (hy : Density.Bulk hu (radial (3-Δ) U (reverse f)) Y)
    (hφ : Mean.Law hu X φ) (hψ : Mean.Law hu Y ψ) :
    Mean.eval φ (outside (3-Δ) U f) = Mean.eval ψ (incoming (3-Δ) (outside (3-Δ) U f)) := by
  have hd : 3-Δ ∈ Ioc (3/2:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  obtain ⟨_,_,h₁,h₂⟩ := covers hd hU hf
  refine tendsto_nhds_unique_of_eventuallyEq (h₁ φ) (h₂ ψ) (.of_forall fun n => ?_)
  have hi := clipped_compact (3-Δ) U f n
  have ho := off (3-Δ) U hf n
  have hh := Density.invert_eval hc (MirrorCap.Shift.dimension hΔ) (hf.smooth _ _) h h'
    (carries _ _ _) hx hy hφ hψ (f := test (3-Δ) U hf n) hi ho
  rw [transformed (Δ := Δ) (a := test (3-Δ) U hf n) (by linarith only [hd.1]) hi ho] at hh
  exact hh

theorem identity (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hU : 0 < U) (hf : Regular f)
    (h : Upper (3-Δ) A (radial (3-Δ) U f))
    (h' : Upper (3-Δ) A (radial (3-Δ) U (reverse f)))
    (hx : Density.Bulk hu (radial (3-Δ) U f) X)
    (hy : Density.Bulk hu (radial (3-Δ) U (reverse f)) Y)
    (hφ : Mean.Law hu X φ) (hψ : Mean.Law hu Y ψ) :
    Mean.eval φ (Radial.density (3-Δ) U f) - Mean.eval ψ (Radial.density (3-Δ) U (reverse f)) =
      Mean.eval φ (inside (3-Δ) U f) - Mean.eval ψ (inside (3-Δ) U (reverse f)) := by
  have hd : 3-Δ ∈ Ioc (3/2:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  have he : reverse (reverse f) = f := by funext x; simp [reverse]
  have h₁ := exchange hc hΔ hU hf h h' hx hy hφ hψ
  have h₂ := exchange hc hΔ hU hf.reverse h' (he.symm ▸ h) hy (he.symm ▸ hx) hψ hφ
  rw [inside_value hd hU hf,inside_value hd hU hf.reverse,h₁,h₂,he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Split
