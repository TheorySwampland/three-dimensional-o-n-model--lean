module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Germs

/-! The same local Ward identity supplies both the exterior curl
test at a conformal maximum and the translation work on the
remaining orbit. Conservation is used only after the zero of
the trace amplitude has been established. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

open Critical.Interaction UniqueCFT.Modular.Inclusion
open Infrared (cluster)
open Infrared.Moving (Chart unitLaw)

structure Euclidean (Q : FieldLaw 2) (F : Entries) : Prop where
  law : Curl.TensorLaw F
  regular : Motion.Regular F
  response : Motion.Response Q F
  exchange : ∀ r > (0:ℝ), PairSwap F r
  contact : ∀ r > (0:ℝ), sameGerm Q F r 0 0
  measured : ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 → Scales Q Δ → Conformal (componentKernel Q) Δ →
    ∀ h : Chart (unitLaw Q) (componentKernel Q) Δ, ∀ i j,
      Curl.Dyadic.Measured h (fun n l y => F n l y i j)

variable {P : FieldLaw 2} {G : ℝ → ℝ} {S : LatticeFamily} {η c C : ℝ}
    (d : Measurements (cluster P G) D)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)
    (he : ∀ Q hQ, Euclidean Q (d.tensor Q hQ))

include hS hg hc hC ho hsub he

theorem Measurements.germs (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) :
    Germs Q (d.tensor Q hQ) := by
  have hw : Motion.Ward Q (d.tensor Q hQ) := Motion.Response.ward (he Q hQ).response
    hS hg ho.strict.gap hc hC (hsub hQ) (he Q hQ).regular
  exact Curl.TensorLaw.germs (F := d.tensor) hS hg ho.strict.gap hc hC hQ (hsub hQ)
    (he Q hQ).law (d.translates Q hQ) (d.follows Q hQ) (Motion.Ward.orthogonal hw) (he Q hQ).measured

theorem Measurements.pair (Q : FieldLaw 2) (hQ : Q ∈ cluster P G)
    (hz : ∀ t > (0:ℝ), ∀ p : Probe, divergence (d.tensor Q hQ) t p = 0) :
    PairWard Q (d.tensor Q hQ) := by
  have hw : Motion.Ward Q (d.tensor Q hQ) := Motion.Response.ward (he Q hQ).response
    hS hg ho.strict.gap hc hC (hsub hQ) (he Q hQ).regular
  have hp := (he Q hQ).law.pair_law (d.translates Q hQ) (d.regular Q hQ)
  have hb := d.estimate hS hg hc hC ho hsub Q hQ
  exact Motion.Ward.pair hw hp (he Q hQ).exchange (fun r hr =>
    hb.far d.positive hS (hsub hQ) (he Q hQ).law (d.translates Q hQ)
      (ho.cluster_strict hQ).2 hr (hp r hr)) (he Q hQ).contact hz

theorem Measurements.recorded {V : cluster P G → Type} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [∀ x, CompleteSpace (V x)]
    {H : ∀ x, Ground (V x)}
    (X : Experiments (d.build hS hg hc hC ho hsub) H)
    (hp : ∀ R ∈ cluster P G, Patch R) :
    Recorded (d.build hS hg hc hC ho hsub) := by
  let L := d.build hS hg hc hC ho hsub
  have hu := d.germs hS hg hc hC ho hsub he
  have hzero {Q : FieldLaw 2} (hQ : Q ∈ cluster P G) : L.amplitude Q = 0 := by
    obtain ⟨R,hR,hmax,e,hlo,hhi,hpow⟩ := X.maximum hS hg hc hC ho hsub hQ
    obtain ⟨hs,hk⟩ := (hp R hR).apply hS hg ho.strict.gap hc hC (hsub hR) hlo hhi hpow
    have hz := (hu R hR).zero (L.bound R hR) hS (hsub hR) hlo hhi hs hk
    exact le_antisymm (hmax.trans_eq ((L.amplitude_eq hR).trans hz)) (L.nonnegative hQ)
  refine ⟨⟨V,_,_,_,H,X⟩,hp,hu,fun Q hQ => d.pair hS hg hc hC ho hsub he Q hQ ?_⟩
  intro t ht p
  let h := L.bound Q hQ
  have hleg : h.leg =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hn := L.reads hS hg ho.strict.gap hc hC hsub hQ (ho.invariant hQ)
      (2*s) (mul_pos two_pos hs)
    rw [show 2*s/2 = s by ring,hzero (ho.invariant hQ _),mul_zero] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hv : (-3:ℝ) • h.vector t = 0 :=
    (h.leg_deriv ht).unique ((hasDerivAt_const t (0 : (L.chart Q hQ).Space)).congr_of_eventuallyEq hleg)
  have hw : h.vector t = 0 := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  exact ((h.property ht).2.2 p).symm.trans (by rw [hw,inner_zero_left])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
