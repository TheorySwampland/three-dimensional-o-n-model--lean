module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round

/-! In the enlarged observation coordinates the background is the
actual first-color source with profile (1+s|x|²/4)^{Δ−3}. Record its
compact positive approximation and all finite exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {μ : FieldLaw 2} {c Δ s : ℝ}

def background (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hs : 0 < s) (x : Field 2) : ℝ :=
  size Δ s * whole hu (stretch Δ hs x)

def base (Δ s : ℝ) (x : Point 2) : ℝ :=
  (1+s*radius x^2/4) ^ (-(3-Δ))

def cutoff (Δ : ℝ) (hs : 0 < s) (n : ℕ) : RealTest :=
  Dilation.probe (unit hs) (Sphere.round (3-Δ) n)

theorem cutoff_apply (Δ : ℝ) (hs : 0 < s) (n : ℕ) (x : Point 2) :
    cutoff Δ hs n x =
      base Δ s x * smoothTransition ((n:ℝ)+1-s*radius x^2) := by
  change Sphere.round (3-Δ) n (sqrt s • x) = _
  rw [round_apply,base,weight]
  simp only [Stress.Geometry.interaction_radius,Stress.Geometry.radius_smul (sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hs.le]

theorem cutoff_window (Δ : ℝ) (hs : 0 < s) (n : ℕ) : Collision.Window (cutoff Δ hs n) := by
  have hR : HasCompactSupport ⇑(Sphere.round (3-Δ) n) := Sphere.compact_roundCut _ _
  refine ⟨hR.comp_homeomorph (Dilation.space (unit hs)).toHomeomorph,fun x => ?_⟩
  rw [cutoff_apply]
  exact mul_nonneg (rpow_nonneg (by positivity) _) (smoothTransition.nonneg _)

theorem cutoff_exhaust (Δ : ℝ) (hs : 0 < s) (x : Point 2) :
    ∀ᶠ n in atTop, cutoff Δ hs n x = base Δ s x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (s*radius x^2)] with n hn
  rw [cutoff_apply,smoothTransition.one_of_one_le (by linarith only [hn]),mul_one]

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hΔ h hz

theorem background_limit (hs : 0 < s) :
    TendstoInMeasure μ.toMeasure
      (fun n x => (c • x) (componentTest 0 (cutoff Δ hs n))) atTop (background hu hs) := by
  have hp := stretch_preserving h hs
  let R := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hp
  have ht := ((R.continuous.tendsto _).comp (round_limit hu hz hΔ)).const_smul (size Δ s)
  have he {f : Field 2 → ℝ} {X : Lp ℝ 2 μ.toMeasure} (hx : ⇑X =ᵐ[μ.toMeasure] f) :
      ⇑(size Δ s • R X) =ᵐ[μ.toMeasure] fun x => size Δ s * f (stretch Δ hs x) := by
    have hr : ⇑(R X) =ᵐ[μ.toMeasure] f ∘ stretch Δ hs :=
      (Lp.coeFn_compMeasurePreserving _ hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)
    filter_upwards [Lp.coeFn_smul (size Δ s) (R X),hr] with x hx he
    rw [hx,Pi.smul_apply,he]
    rfl
  refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun n => ?_) (he (whole_ae hu hz))
  exact (he (roundSample_ae hu n)).trans (.of_forall fun x => stretch_read c Δ hs x _)

theorem background_exp (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hs : 0 < s) (t : ℝ) :
    Integrable (fun x => exp (t * background hu hs x)) μ.toMeasure := by
  simp only [background,← mul_assoc]
  exact (stretch_preserving h hs).integrable_comp_of_integrable
    (whole_laplace hu hm hΔ hz (t * size Δ s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
