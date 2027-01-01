module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Variation.Affine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The derivative consists of the field response and the drift of the counted coefficient. Both contributions remain on the original translated window. -/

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

theorem leg_change (F : Frame) (u : ℝ) (f ω g : Point 2 → ℝ) :
    leg F u 0 f ω g =
      tiltLeg F u 0 f (driveTest F f ω g) ω -
        (Source.Insertion.drift F.ν (F.t+ω 0)*f 0*g 0) • F.point 0 := by
  funext σ
  simp only [leg,charge,tiltLeg,Frame.position_zero,driveTest,Pi.mul_apply,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem length_derivative (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A)
    (hW : Continuous W) (hk : HasCompactSupport W)
    (ho : Continuous ω) (hg : Continuous g) (hy : IsBoundedObservable Y)
    (hf : CompactSource (F.source W ω))
    (hd : CompactSource (driveTest F (F.source W ω) ω g)) (u : ℝ) :
    let f := F.source W ω
    deriv (fun t : ℝ =>
      let L := ω + t • g
      let b := F.source W L
      cov F b (F.insert u 0 b L) Y) 0 =
        effect F u f (driveTest F f ω g) ω Y -
          Source.Insertion.drift F.ν (F.t+ω 0)*f 0*g 0*cov F f (F.point 0) Y := by
  intro f
  have hh := Source.Insertion.cov_derivative hρ
    (Source.Insertion.source_curve hν hW hk ho hg)
    (Source.Insertion.insert_tangent hν hρ ha hW hk ho hg u 0)
    (Tangent.constant hy)
  have he := (limits hρ ha hf hd u 0 ω).2
  have hw := Frame.covered_weight hρ hf
  have hi := hh.deriv
  simp only [zero_smul,add_zero,zero_right] at hi
  rw [hi,leg_change,Cloud.cov_sub hw he ((point_bounded hρ 0).smul _) hy,
    Cloud.cov_smul,effect,sub_add_eq_add_sub]

theorem response_linear {w : Window} {σ : ℝ} {c d y : Point 2}
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (ha : IsBoundedObservable F.A)
    (hf : 0 < w.f) (hs : 0 < σ) (hg : Continuous g)
    (hb : CompactSource (F.source (window w d) (length t σ c)))
    (hu : CompactSource g₁) (hv : CompactSource g₂)
    (h : driveTest F (F.source (window w d) (length t σ c)) (length t σ c) g =
      K • (g₁-g₂)) :
    let L := length t σ c
    let b := F.source (window w d) L
    response F w t σ c d y g =
      K * (effect F w.u b g₁ L (F.point y) - effect F w.u b g₂ L (F.point y)) -
        Source.Insertion.drift F.ν (F.t+L 0)*b 0*g 0*cov F b (F.point 0) (F.point y) := by
  intro L b
  have hW : Continuous (window w d) :=
    (Equator.Quiet.Profile.Insertion.cut_smooth _).continuous.comp
      (continuous_id.add continuous_const)
  have hk : HasCompactSupport (window w d) := by
    have ht := Equator.Quiet.Profile.Insertion.cut_compact hf
    exact ht.comp_homeomorph (Homeomorph.addRight d)
  have ho : Continuous L := by
    unfold L length
    refine continuous_const.add (Continuous.log ?_ (fun p => (Motion.D_pos hs.le _).ne'))
    unfold Motion.D Motion.Q Source.quadratic
    have hsc : Continuous (fun y : Point 2 => exp (-t) • (y+c)) := by fun_prop
    exact continuous_const.add (continuous_const.mul
      ((Equator.Quiet.Sphere.smooth_radius.continuous.div_const _).comp
        hsc))
  have hd : CompactSource (driveTest F (F.source (window w d) L) L g) := by
    rw [show driveTest F (F.source (window w d) L) L g = K • (g₁-g₂) from h]
    exact ⟨(hu.sub hv).integrable.smul _,(hu.sub hv).compact.smul_left (f := fun _ => K)⟩
  unfold response
  rw [length_derivative hν hρ ha hW hk ho hg (point_bounded hρ y) hb hd,h,
    effect_linear hρ ha hb hu hv (point_bounded hρ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
