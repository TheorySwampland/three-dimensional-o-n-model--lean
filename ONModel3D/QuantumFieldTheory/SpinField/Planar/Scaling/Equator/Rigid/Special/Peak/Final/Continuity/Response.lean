module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Variation

/-! Continuity of the two marked response on a compact
parameter space. This concerns fixed physical lattice parameters
and allows the geometric variables to move independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Critical NonGaussian Set MeasureTheory Real Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Insertion (driveTest cov cum leg mass_pos response_eq)
open QFTInfra.Foundation (Point)

variable {A : Type*} [TopologicalSpace A] [CompactSpace A] [FirstCountableTopology A]
    {F : Frame} {f L B : A → Point 2 → ℝ} {W : Point 2 → ℝ}
    {X Y Z : A → Observable}

theorem tilted (hρ : 0 < F.ρ) (h : Supported f) (hx : Bounded X) :
    Continuous (fun a => F.mean (f a) (X a)) := by
  have hw : Bounded (fun a => F.weight (f a)) := (h.field hρ).exp
  exact ((hx.mul hw).expectation F.ν).div (hw.expectation F.ν)
    (fun a => (mass_pos (hw.at_value a)).ne')

theorem covariance (hρ : 0 < F.ρ) (h : Supported f) (hx : Bounded X) (hy : Bounded Y) :
    Continuous (fun a => cov F (f a) (X a) (Y a)) :=
  (tilted hρ h (hx.mul hy)).sub ((tilted hρ h hx).mul (tilted hρ h hy))

theorem cumulant (hρ : 0 < F.ρ) (h : Supported f) (hx : Bounded X) (hy : Bounded Y)
    (hz : Bounded Z) : Continuous (fun a => cum F (f a) (X a) (Y a) (Z a)) :=
  ((covariance hρ h (hx.mul hy) hz).sub
    ((covariance hρ h hx hz).mul (tilted hρ h hy))).sub
      ((tilted hρ h hx).mul (covariance hρ h hy hz))

theorem response (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hW : Continuous W) (hk : HasCompactSupport W)
    (hL : Continuous (Function.uncurry L)) (hB : Continuous (Function.uncurry B))
    (u v : ℝ) (z : Site) :
    Continuous (fun a => F.response u v z W (L a) (B a)) := by
  have hf := source hν hW hk hL
  have h₀ := insert hν hρ hA hf hL u 0
  have h₁ := insert hν hρ hA hf hL v z
  have hi := differentiated hν hρ hA hf hL hB
  have hd := (variation hν hf hL hB).field hρ
  refine (((covariance hρ hf (hi u 0) h₁).add (covariance hρ hf h₀ (hi v z))).add
    (cumulant hρ hf h₀ h₁ hd)).congr ?_
  intro a
  exact (response_eq hν hρ hA hW hk
    (show Continuous (L a) from hL.comp (continuous_const.prodMk continuous_id))
    (show Continuous (B a) from hB.comp (continuous_const.prodMk continuous_id)) u v z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end
