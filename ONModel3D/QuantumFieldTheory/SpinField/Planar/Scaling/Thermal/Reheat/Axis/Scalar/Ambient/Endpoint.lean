module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Maximum

/-! An ambient spacetime suffices to reach a conformal endpoint of the heated orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis.MagneticNet (LocalEmbedding)
open UniqueCFT.Modular.Inclusion (Ground)
open Infrared (cluster)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C D : ℝ}

variable (d : Plate.Measurements (cluster P G) D)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)
    (he : ∀ Q hQ, Plate.Euclidean Q (d.tensor Q hQ))
    (X : Observed (d.build hS hg hc hC ho hsub))

include hS hg hc hC ho hsub he X

theorem vanishes (hQ : Q ∈ cluster P G) :
    ∀ t > (0:ℝ), ∀ p : Probe, divergence (d.tensor Q hQ) t p = 0 := by
  let L := d.build hS hg hc hC ho hsub
  have hu := d.germs hS hg hc hC ho hsub he
  have hzero {Q : FieldLaw 2} (hQ : Q ∈ cluster P G) : L.detection Q = 0 := by
    obtain ⟨R,hR,hmax,e,hlo,hhi,hpow⟩ := maximum X hS hg hc hC ho hsub hQ
    obtain ⟨hs,hk⟩ := (patch X hS hg hc hC ho hsub hR).apply hS hg ho.strict.gap hc hC (hsub hR) hlo hhi hpow
    have hz : (L.bound R hR).vector 1 = 0 := (hu R hR).vector_zero (L.bound R hR) hS (hsub hR) hlo hhi hs hk
    change L.detection Q ≤ L.detection R at hmax
    rw [L.detection_eq hR,hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hmax
    exact le_antisymm hmax (L.detection_nonnegative hQ)
  exact L.divergence_zero hS hg ho.strict.gap hc hC hsub hQ (ho.invariant hQ) (fun _ => hzero)

theorem endpoint (hQ : Q ∈ cluster P G) :
    Scales Q (axisDimension Q) ∧ Conformal (componentKernel Q) (axisDimension Q) := by
  have hz := vanishes d hS hg hc hC ho hsub he X hQ
  have hw := d.pair hS hg hc hC ho hsub he Q hQ hz
  obtain ⟨hlo,hhi,h⟩ := hw.power hS hg ho.strict.gap hc hC (hsub hQ) hz
  exact (patch X hS hg hc hC ho hsub hQ).apply hS hg ho.strict.gap hc hC (hsub hQ) hlo hhi h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient
end
