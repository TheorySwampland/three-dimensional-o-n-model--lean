module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Covariance
import UniqueCFT.Conformal.Pressure.ThinFrame

/-! A vacuum symmetry of the open plane algebras and the spatial translations
preserves the full open spacetime net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Set
open Equator.Loop.Time.Lower
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (above open_above plane)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_above_zero)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Set ℂ → VonNeumannAlgebra H} {T : Translation H} {Ω : H} {U : Motion H}

theorem field_invariant (hS : ∀ D, IsOpen D → conjugate U (S D) = S D)
    (hcomm : ∀ p x, U (T.op p x) = T.op p (U x))
    {O : Set Point} (ho : IsOpen O) :
    conjugate U (Surface.field T S O) = Surface.field T S O := by
  have hstage (s : ℝ) :
      conjugate U (Surface.stage T S s (Surface.sectionAt s O)) =
        Surface.stage T S s (Surface.sectionAt s O) := by
    have he : U * translation T (Surface.slice s 0) = translation T (Surface.slice s 0) * U :=
      LinearIsometryEquiv.ext (hcomm (Surface.slice s 0))
    rw [Surface.stage, ← conjugate_mul, he, conjugate_mul,
      hS _ (Surface.section_open s ho)]
  refine le_antisymm (Surface.conjugate_field_le.mpr fun s => ?_) (Surface.field_le.mpr fun s => ?_)
  · rw [hstage]
    exact Surface.stage_le T S s O
  · rw [← hstage]
    exact conjugate_mono U (Surface.stage_le T S s O)

theorem surface_invariant (hspeed : Surface.Speed T S) (hgenerated : Generated S)
    (hv : ∀ p, T.op p Ω = Ω)
    (hcy : ∀ D, IsOpen D → D.Nonempty → UniqueCFT.Modular.Cyclic (S D) Ω)
    (hS : ∀ D, IsOpen D → conjugate U (S D) = S D)
    (hcomm : ∀ p x, U (T.op p x) = T.op p (U x)) {O : Set Point} (ho : IsOpen O) :
    conjugate U ((Surface.openGround (Surface.ground hspeed hgenerated hv hcy)).net.alg O) =
      (Surface.openGround (Surface.ground hspeed hgenerated hv hcy)).net.alg O := by
  change conjugate U (Surface.field T S (interior O)) = Surface.field T S (interior O)
  rw [ho.interior_eq]
  exact field_invariant hS hcomm ho

theorem wedge_invariant {G : Ground H}
    (hplane : ∀ D, IsOpen D → planeNet G.net D = S D)
    (hS : ∀ D, IsOpen D → conjugate U (S D) = S D) :
    conjugate U (G.net.cut 0) = G.net.cut 0 := by
  rw [← planeNet_above_zero, hplane _ (open_above 0)]
  exact hS _ (open_above 0)

theorem surface_spatial_symmetry (hspeed : Surface.Speed T S) (hgenerated : Generated S)
    (hv : ∀ p, T.op p Ω = Ω)
    (hcy : ∀ D, IsOpen D → D.Nonempty → UniqueCFT.Modular.Cyclic (S D) Ω)
    (hT : T.Covariant (Surface.openGround (Surface.ground hspeed hgenerated hv hcy)).net.alg)
    (hspec : Spectrum T)
    (hplane : ∀ D, IsOpen D →
      planeNet (Surface.openGround (Surface.ground hspeed hgenerated hv hcy)).net D = S D)
    (hu : U Ω = Ω) (hS : ∀ D, IsOpen D → conjugate U (S D) = S D)
    (hspace : ∀ y : ℂ, ∀ x, U (T.op (plane y) x) = T.op (plane y) (U x)) :
    (∀ p x, U (T.op p x) = T.op p (U x)) ∧
    ∀ O, IsOpen O →
      conjugate U ((Surface.openGround (Surface.ground hspeed hgenerated hv hcy)).net.alg O) =
        (Surface.openGround (Surface.ground hspeed hgenerated hv hcy)).net.alg O := by
  let G := Surface.openGround (Surface.ground hspeed hgenerated hv hcy)
  have hcomm := commute_translation (G := G) hT hv hspec hu (wedge_invariant hplane hS) hspace
  exact ⟨hcomm, fun _ ho => surface_invariant hspeed hgenerated hv hcy hS hcomm ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
end
