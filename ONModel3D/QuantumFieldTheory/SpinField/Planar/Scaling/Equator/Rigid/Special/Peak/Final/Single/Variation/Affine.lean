module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Variation of a corrected scalar paired with one fixed sensor. The affine derivative is linear in every signed source direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one cut_zero)
open Source
variable {s : Schedule F.ν B} {n m k : ℕ} {E J η : ℝ}
open Source.Expansion (affine_blank)
variable {θ : ℝ}
open Source.Insertion (leg charge drift driveTest Tangent cov_comm cum point_bounded)
open Source.Expansion (tiltLeg limits)
variable {W G g₁ g₂ : Point 2 → ℝ}

def effect (F : Frame) (u : ℝ) (f g ω : Point 2 → ℝ) (Y : Observable) :=
  cov F f (tiltLeg F u 0 f g ω) Y +
  cum F f (F.insert u 0 f ω) Y (F.field g)

theorem zero_right (F : Frame) (f : Point 2 → ℝ) (X : Observable) : cov F f X 0 = 0 := by
  have he : F.mean f 0 = 0 := by simp [Frame.mean,Gap.Pressure.tilted]
  simp [cov,he]

theorem effect_hasDeriv (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hy : IsBoundedObservable Y)
    (u : ℝ) (ω : Point 2 → ℝ) :
    HasDerivAt (fun t => cov F (affine f g t) (F.insert u 0 (affine f g t) ω) Y)
      (effect F u f g ω Y) 0 := by
  simpa only [effect,show affine f g 0 = f by simp [affine],zero_right,add_zero] using
    Expansion.affine_covariance hρ hf hg (Expansion.leg_path hρ ha hf hg u 0 ω)
      (Tangent.constant hy)

theorem field_linear (hρ : 0 < F.ρ) (hg : CompactSource g₁) (hk : CompactSource g₂) (K : ℝ) :
    F.field (K • (g₁-g₂)) = K • (F.field g₁-F.field g₂) := by
  rw [← Frame.field_sub hρ hg.integrable hk.integrable]
  funext σ
  simp only [Frame.field,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem tilt_linear (hρ : 0 < F.ρ) (hg : CompactSource g₁) (hk : CompactSource g₂)
    (K u : ℝ) (f ω : Point 2 → ℝ) :
    tiltLeg F u 0 f (K • (g₁-g₂)) ω =
      K • (tiltLeg F u 0 f g₁ ω - tiltLeg F u 0 f g₂ ω) := by
  have hi : F.removed u 0 (K • (g₁-g₂)) =
      K • (F.removed u 0 g₁ - F.removed u 0 g₂) := by
    funext p
    simp only [Frame.removed,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [tiltLeg,hi,field_linear hρ (hg.removed F u 0) (hk.removed F u 0)]
  funext σ
  simp only [tiltLeg,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem cov_linear {Z : Observable} (hw : IsBoundedObservable (F.weight f))
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hz : IsBoundedObservable Z) (K : ℝ) :
    cov F f X (K • (Y-Z)) = K * (cov F f X Y - cov F f X Z) := by
  rw [cov_comm,Cloud.cov_smul,Cloud.cov_sub hw hy hz hx,cov_comm _ _ Y,cov_comm _ _ Z]

theorem effect_linear (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g₁) (hk : CompactSource g₂)
    (hy : IsBoundedObservable Y) (K u : ℝ) (ω : Point 2 → ℝ) :
    effect F u f (K • (g₁-g₂)) ω Y =
      K * (effect F u f g₁ ω Y - effect F u f g₂ ω Y) := by
  obtain ⟨hx,hu⟩ := limits hρ ha hf hg u 0 ω
  have hv := (limits hρ ha hf hk u 0 ω).2
  have hw := Frame.covered_weight hρ hf
  have hm := Frame.covered_field hρ hg
  have hn := Frame.covered_field hρ hk
  rw [effect,tilt_linear hρ hg hk,Cloud.cov_smul,Cloud.cov_sub hw hu hv hy,
    field_linear hρ hg hk,cum,
    cov_linear hw (X := F.insert u 0 f ω*Y) (hx.mul hy) hm hn,
    cov_linear hw hx hm hn,cov_linear hw hy hm hn]
  unfold effect cum
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
