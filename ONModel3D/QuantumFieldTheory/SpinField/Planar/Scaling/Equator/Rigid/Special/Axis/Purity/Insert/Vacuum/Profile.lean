module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Scale

/-! A dilation on the plane acts on each smoothed word by scaling
the probability profiles and multiplying by a field factor per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Planar.Recovery.Plane (futureSpace project space)
open Radial.Element (Admissible)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Critical.Interaction (Scales)
open Equator.Quiet.Level (Keeps)
open Equator.Quiet.Level.Disk (scale_keeps scaleField scaleTest scaleField_apply)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex


variable {s Δ : ℝ} (hs : 0 < s)

/-- A mass-preserving dilation of a real test. -/
def profile (f : RealTest) : RealTest := Collision.Radial.density ⟨s⁻¹, inv_pos.mpr hs⟩ f

theorem profile_bump {x : Location} {r : ℝ} {f : RealTest} (hf : IsUnitBumpAt f x r) :
    IsUnitBumpAt (profile hs f) (s • x) (s * r) := by
  have h := Collision.Radial.density_bump ⟨s⁻¹, inv_pos.mpr hs⟩ (x := s • x)
    (show IsUnitBumpAt f (s⁻¹ • s • x) r by rwa [inv_smul_smul₀ hs.ne'])
  simpa only [profile, inv_inv] using h

theorem profile_component (Δ : ℝ) (i : Fin 2) (f : RealTest) :
    scaleTest Δ hs (componentTest (N := 2) i f) =
      (s ^ Δ : ℝ) • componentTest (N := 2) i (profile hs f) := by
  let b : Spacing := ⟨s⁻¹, inv_pos.mpr hs⟩
  have h : componentTest (N := 2) i (profile hs f) =
      b.val ^ 3 • Scaling.Dilation.pull b (componentTest i f) :=
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))).map_smul
      (b.val ^ 3) (Scaling.Dilation.probe b f)
  have he : s ^ (Δ - 3) = s ^ Δ * b.val ^ 3 := by
    rw [Real.rpow_sub hs, div_eq_mul_inv]
    change _ = _ * (s⁻¹) ^ 3
    rw [inv_pow, show s ^ (3 : ℝ) = s ^ 3 by norm_cast]
  rw [h, smul_smul, ← he]
  rfl

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)

theorem packet_scale (hd : Scales g.Q Δ) {m : ℕ} (l : Fin m → Fin 2) (f : Fin m → RealTest) :
    (scale_keeps hd hs).act (project g.Q (packet g l f)) =
      (((s ^ Δ) ^ m : ℝ) : ℂ) • project g.Q (packet g l (profile hs ∘ f)) := by
  rw [Keeps.act_project, ← map_smul]
  refine congrArg (project g.Q) (Lp.ext ?_)
  refine ((scale_keeps hd hs).lift_ae _).trans
    (((scale_keeps hd hs).preserving.quasiMeasurePreserving.ae_eq_comp (packet_ae g l f)).trans ?_)
  filter_upwards [Lp.coeFn_smul (((s ^ Δ) ^ m : ℝ) : ℂ) (packet g l (profile hs ∘ f)),
    packet_ae g l (profile hs ∘ f)] with ω h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  simp only [Function.comp_apply, scaleField_apply, profile_component, map_smul,
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
