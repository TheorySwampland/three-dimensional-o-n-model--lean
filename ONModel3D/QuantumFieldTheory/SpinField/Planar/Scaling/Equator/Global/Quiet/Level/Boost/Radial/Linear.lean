module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Radial.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Tangent.Boundary

/-! Linear and reflection identities for the normalized plane traces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology ContDiff

variable {d c Δ : ℝ} {n i : ℕ}

open Rigid.Special.Axis.Margin (slabTest slabTime)
open Rigid.Special.Axis.Reading (event)

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {ψ χ : Plane → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

def Reads (hm : RepresentsMoments Q M) (c : ℝ) : Prop :=
  ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∃ X, RayReading hm c ψ X

theorem mirror (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (h : RayReading hm c ψ X) : RayReading hm c (ψ ∘ reversePlane) (Tangent.opposite ht X) := by
  obtain ⟨A,b,hA⟩ := h
  obtain ⟨A',b',hA'⟩ := b.mirror (ht π)
  refine ⟨A',b',(Lp.coeFn_compMeasurePreserving X (ht π)).trans ?_⟩
  filter_upwards [hA',(ht π).quasiMeasurePreserving.ae_eq_comp hA] with w hw hw'
  rw [hw]
  exact hw'

include hu

theorem unique (h : RayReading hm c ψ X) (h' : RayReading hm c ψ Y) : X = Y := by
  obtain ⟨_,b,-⟩ := id h
  exact tendsto_nhds_unique (h.limit hu b.smooth b.compact) (h'.limit hu b.smooth b.compact)

theorem sub (b : Reads hm c) (h : RayReading hm c ψ X) (g : RayReading hm c χ Y) :
    RayReading hm c (ψ-χ) (X-Y) := by
  obtain ⟨_,f,-⟩ := id h
  obtain ⟨_,k,-⟩ := id g
  obtain ⟨Z,hZ⟩ := b _ (f.smooth.sub k.smooth) (f.compact.sub k.compact)
  have he : X-Y = Z := by
    refine tendsto_nhds_unique (((h.limit hu f.smooth f.compact).sub
      (g.limit hu k.smooth k.compact)).congr fun m => ?_)
      (hZ.limit hu (f.smooth.sub k.smooth) (f.compact.sub k.compact))
    rw [reading_sub]
    refine congrArg (reading hu) (SchwartzMap.ext fun x => ?_)
    change slabTime m (event x).1 * ψ (event x).2 - slabTime m (event x).1 * χ (event x).2 =
      slabTime m (event x).1 * (ψ (event x).2 - χ (event x).2)
    rw [mul_sub]
  rwa [he]

theorem zero (b : Reads hm c) : RayReading hm c 0 0 := by
  obtain ⟨Z,hZ⟩ := b 0 (contDiff_const) HasCompactSupport.zero
  simpa only [sub_self] using sub hu b hZ hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial
end
