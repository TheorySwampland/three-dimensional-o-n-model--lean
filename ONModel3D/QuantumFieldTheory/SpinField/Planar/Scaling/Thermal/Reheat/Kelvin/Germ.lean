module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Trace

/-! A second route to the thermal Kelvin endpoint. The true scalar
primitive on the exterior sphere replaces the mirror-odd hypothesis.
The absence of an internal state of energy one was proved on the
moving-temperature realizations themselves. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram UniqueCFT.Modular.Inclusion
open scoped Topology

namespace Axis.Scalar

variable {P : FieldLaw 2} {G : ℝ → ℝ} {D : ℝ}

def Recorded (L : TensorFamily (Infrared.cluster P G) D) : Prop :=
  (∃ (V : Infrared.cluster P G → Type) (_ : ∀ x, NormedAddCommGroup (V x))
    (_ : ∀ x, InnerProductSpace ℂ (V x)) (_ : ∀ x, CompleteSpace (V x)) (H : ∀ x, Ground (V x)),
    Experiments L H) ∧ (∀ Q ∈ Infrared.cluster P G, Patch Q) ∧
    (∀ Q hQ, Germs Q (L.tensor Q hQ)) ∧ (∀ Q hQ, PairWard Q (L.tensor Q hQ))

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {L : TensorFamily (Infrared.cluster P G) D} (d : Recorded L)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : Infrared.cluster P G ⊆ family S)

include d hS hg hc hC ho hsub

theorem Recorded.zero (hQ : Q ∈ Infrared.cluster P G) : L.amplitude Q = 0 := by
  obtain ⟨⟨_,_,_,_,_,X⟩,hp,hr,_⟩ := d
  obtain ⟨R,hR,hmax,e,hlo,hhi,he⟩ := X.maximum hS hg hc hC ho hsub hQ
  obtain ⟨hs,hk⟩ := (hp R hR).apply hS hg ho.strict.gap hc hC (hsub hR) hlo hhi he
  have hz := (hr R hR).zero (L.bound R hR) hS (hsub hR) hlo hhi hs hk
  exact le_antisymm (hmax.trans_eq ((L.amplitude_eq hR).trans hz)) (L.nonnegative hQ)

theorem Recorded.vanishes (hQ : Q ∈ Infrared.cluster P G)
    (t : ℝ) (ht : 0 < t) (p : Probe) : divergence (L.tensor Q hQ) t p = 0 := by
  let h := L.bound Q hQ
  have he : h.leg =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hn := L.reads hS hg ho.strict.gap hc hC hsub hQ (ho.invariant hQ)
      (2*s) (mul_pos two_pos hs)
    rw [show 2*s/2 = s by ring,
      d.zero hS hg hc hC ho hsub (ho.invariant hQ _),mul_zero] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hv : (-3:ℝ) • h.vector t = 0 :=
    (h.leg_deriv ht).unique ((hasDerivAt_const t (0 : (L.chart Q hQ).Space)).congr_of_eventuallyEq he)
  have hw : h.vector t = 0 := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  rw [← (h.property ht).2.2,hw,inner_zero_left]

theorem Recorded.endpoint (hQ : Q ∈ Infrared.cluster P G) :
    Scales Q (axisDimension Q) ∧ Conformal (componentKernel Q) (axisDimension Q) := by
  have hz := d.vanishes hS hg hc hC ho hsub hQ
  obtain ⟨_,hp,_,hw⟩ := d
  obtain ⟨hlo,hhi,h⟩ := (hw Q hQ).power hS hg ho.strict.gap hc hC (hsub hQ) hz
  exact (hp Q hQ).apply hS hg ho.strict.gap hc hC (hsub hQ) hlo hhi h

end Axis.Scalar

theorem Kelvin.End.of_germs {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (ht : LocalTests hν hS hp hr)
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (_h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
      Length.Return.Powers 1 η C → Orbit P (profile P) η →
      Infrared.cluster P (profile P) ⊆ family S →
      ∃ D : ℝ, ∃ L : Axis.Scalar.TensorFamily (Infrared.cluster P (profile P)) D,
        Axis.Scalar.Recorded L) :
    Kelvin.End ν S p hS := by
  apply Kelvin.End.of_panel hν hS hp hr ht Infrared.Panel.White.thermal_step
  intro u Q P h hz hn η C hη hη' hC hg ho Y hY
  have hT := hr.tendsto_T hν hp
  have hl := axis_limit hν hS hp h hT zero_le_one
  have hpos := zero_lt_one.trans_le hC
  have hc := inv_pos.mpr hpos
  have hs := ho.cluster_subset hS h hT zero_le_one hz hl hg.growth hc
  obtain ⟨_,_,d⟩ := hd u Q P h hz hn η C hη hη' hC hg ho hs
  exact ⟨_,d.endpoint hS hg.growth hc hpos ho hs hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
