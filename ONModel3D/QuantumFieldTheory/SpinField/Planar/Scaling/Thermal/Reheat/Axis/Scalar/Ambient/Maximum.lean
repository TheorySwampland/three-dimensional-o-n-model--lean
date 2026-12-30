module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Reading

/-! At an ambient maximum the infrared orbit reaches an exact magnetic power. -/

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

/-- The axial derivative reading is only required at a maximizing orbit. -/
def Observed (L : TensorFamily (cluster P G) D) : Prop :=
  ∀ Q hQ, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (N : Ground E),
      Extension N ∧ MagneticPulses Q N ∧
      ((∀ s, L.detection (action s Q) ≤ L.detection Q) → Reading (L.bound Q hQ))

variable {L : TensorFamily (cluster P G) D} (h : Observed L)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)

include h hS hg hc hC ho hsub

theorem patch (hQ : Q ∈ cluster P G) : Patch Q := by
  obtain ⟨_,_,_,_,_,he,hm,_⟩ := h Q hQ
  exact he.patch hm hS hg ho.strict.gap hc hC (hsub hQ)

theorem maximum (hQ : Q ∈ cluster P G) :
    ∃ R ∈ Infrared.cluster P G, L.detection Q ≤ L.detection R ∧
      ∃ Δ : ℝ, 1/2 < Δ ∧ Δ < 3/4 ∧ ∀ r > (0:ℝ), profile R r = r ^ (-2*Δ) := by
  have : TopologicalSpace.MetrizableSpace (Infrared.cluster P G) := ho.metrizable
  obtain ⟨B,hB,hmax⟩ := ho.isCompact.exists_isMaxOn ⟨Q,hQ⟩ L.detection_continuous
  have hm (s : ℝ) : L.detection (action s B) ≤ L.detection B := hmax (ho.invariant hB s)
  obtain ⟨_,_,_,_,_,_,_,hx⟩ := h B hB
  have hη := ho.strict.gap
  have he := (hx hm).fixed (L := L) (hQ := hB) hS hg hc hC ho hsub hm
  obtain ⟨R,hR,s,q,hs,hlo,hhi,hy,hbd⟩ := support hS hg hη hc hC ho hsub hB
  have hin : Tendsto (fun i => action (s i) B) atTop (𝓝[Infrared.cluster P G] R) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,.of_forall fun i => ho.invariant hB (s i)⟩
  have hlim : Tendsto (fun _ : ℕ => L.detection B) atTop (𝓝 (L.detection R)) := by
    simpa only [Function.comp_def,he] using (L.detection_continuous R hR).tendsto.comp hin
  refine ⟨R,hR,(hmax hQ).trans_eq (tendsto_nhds_unique tendsto_const_nhds hlim),
    q/2,by linarith only [hlo],by linarith only [hhi],?_⟩
  obtain ⟨_,_,_,_,_,he,hm,_⟩ := h R hR
  have hp := he.power hm hS hg hη hc hC (hsub hR) (one_pos.trans hlo) hy hbd
  intro r hr
  rw [component R hr,hp r hr,← mul_assoc,← component R one_pos,
    (ho.cluster_strict hR).1,one_mul,show -2 * (q / 2) = -q by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient
end
