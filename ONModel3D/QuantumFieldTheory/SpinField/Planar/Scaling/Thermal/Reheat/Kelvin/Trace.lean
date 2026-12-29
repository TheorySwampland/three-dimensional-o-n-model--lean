module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Vanishing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Result

/-! From the two physical measurements on a heated orbit to the
Kelvin endpoint. The exterior comparison is the moving white-strip
theorem. For the endpoint, the two-point Ward flux and the compact
trace maximum act on the same traceless tensor. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram UniqueCFT.Modular.Inclusion
open scoped Topology

namespace Axis.Scalar

def Measurements (P : FieldLaw 2) (G : ℝ → ℝ) : Prop :=
  ∃ (D : ℝ) (L : TensorFamily (Infrared.cluster P G) D)
    (V : Infrared.cluster P G → Type) (_ : ∀ x, NormedAddCommGroup (V x))
    (_ : ∀ x, InnerProductSpace ℂ (V x)) (_ : ∀ x, CompleteSpace (V x)) (H : ∀ x, Ground (V x)),
    Experiments L H ∧ (∀ Q ∈ Infrared.cluster P G, Patch Q) ∧
    (∀ Q hQ, RadialTest Q (L.tensor Q hQ)) ∧ (∀ Q hQ, PairWard Q (L.tensor Q hQ))

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C : ℝ}

theorem Measurements.endpoint (d : Measurements P G)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : Infrared.cluster P G ⊆ family S)
    (hQ : Q ∈ Infrared.cluster P G) :
    Scales Q (axisDimension Q) ∧ Conformal (componentKernel Q) (axisDimension Q) := by
  obtain ⟨_,L,_,_,_,_,_,X,hp,hr,hw⟩ := d
  have hz := X.vanishes hS hg hc hC ho hsub hp hr hQ
  obtain ⟨hlo,hhi,h⟩ := (hw Q hQ).power hS hg ho.strict.gap hc hC (hsub hQ) hz
  exact (hp Q hQ).apply hS hg ho.strict.gap hc hC (hsub hQ) hlo hhi h

end Axis.Scalar

theorem Kelvin.End.of_trace {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hr : Bond.Recovers ν hS p) (ht : LocalTests hν hS hp hr)
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (_h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
      Length.Return.Powers 1 η C → Orbit P (profile P) η →
      Infrared.cluster P (profile P) ⊆ family S → Axis.Scalar.Measurements P (profile P)) :
    Kelvin.End ν S p hS := by
  apply Kelvin.End.of_panel hν hS hp hr ht Infrared.Panel.White.thermal_step
  intro u Q P h hz hn η C hη hη' hC hg ho Y hY
  have hT := hr.tendsto_T hν hp
  have hl := axis_limit hν hS hp h hT zero_le_one
  have hpos := zero_lt_one.trans_le hC
  have hc := inv_pos.mpr hpos
  have hs := ho.cluster_subset hS h hT zero_le_one hz hl hg.growth hc
  exact ⟨_,(hd u Q P h hz hn η C hη hη' hC hg ho hs).endpoint hS hg.growth hc hpos ho hs hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
