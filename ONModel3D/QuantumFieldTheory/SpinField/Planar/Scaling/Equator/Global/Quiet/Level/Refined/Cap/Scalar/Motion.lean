module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Chart
import UniqueCFT.Conformal.Modular.Limit.Base

/-! A vacuum preserving motion transports angular continuation
to the new disk. It suffices that the scalar test set is invariant
and the spin reflection commutes there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Filter Set MeasureTheory
open Planar.Recovery.Plane (space)
open Level.Even.Sign (antipode)
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)

variable {Q : FieldLaw 2} {c Δ : ℝ} {k : Keeps Q antipode} {d : Law Q c Δ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω : H} {U V W : Motion H} {S : Set H}

structure Acts (S : Set H) (Ω : H) (U V : Motion H) : Prop where
  fixed : V Ω = Ω
  maps : MapsTo V S S
  onto : SurjOn V S S
  sign : ∀ z ∈ S, U (V z) = V (U z)

omit [CompleteSpace H] in
theorem Acts.mul (hv : Acts S Ω U V) (hw : Acts S Ω U W) : Acts S Ω U (V*W) := by
  refine ⟨?_,hv.maps.comp hw.maps,hv.onto.comp hw.onto,?_⟩
  · change V (W Ω) = _
    rw [hw.fixed,hv.fixed]
  intro z hz
  change U (V (W z)) = V (W (U z))
  rw [hv.sign _ (hw.maps hz),hw.sign z hz]

omit [CompleteSpace H] in
theorem Acts.inverse (hv : Acts S Ω U V) : Acts S Ω U V⁻¹ := by
  have hm : MapsTo V.symm S S := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hv.onto hx
    rwa [V.symm_apply_apply]
  refine ⟨V.symm_apply_eq.mpr hv.fixed.symm,hm,fun x hx =>
    ⟨V x,hv.maps hx,V.symm_apply_apply x⟩,?_⟩
  intro x hx
  refine V.injective ?_
  change V (U (V.symm x)) = V (V.symm (U x))
  rw [← hv.sign _ (hm hx),V.apply_symm_apply,V.apply_symm_apply]

namespace Chart

variable (b : Chart M Ω U S d k)

theorem image : ∀ a : Test Q c, b.embed a.wave ∈ S := by
  intro a
  exact b.sector.le (show b.embed a.wave ∈ generators b.embed c from ⟨a,rfl⟩)

def moved (hv : Acts S Ω U V) (hm : conjugate V M = N) : Chart N Ω U S d k where
  embed := V.toLinearIsometry.comp b.embed
  cyclic := cyclic_conjugate b.cyclic hv.fixed hm
  dual := cyclic_conjugate b.dual hv.fixed (by rw [← hm,conjugate_commutant])
  unit := (congrArg V b.unit).trans hv.fixed
  sector := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      exact hv.maps (b.image a)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hv.onto hz
    rw [← b.sector] at hy
    obtain ⟨a,rfl⟩ := hy
    exact ⟨a,rfl⟩
  angular := by
    intro θ hθ X hX
    exact move b.cyclic b.dual _ _ hm hv.fixed (b.angular θ hθ X hX)
  sign a := (hv.sign _ (b.image a)).trans (congrArg V (b.sign a))

end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
