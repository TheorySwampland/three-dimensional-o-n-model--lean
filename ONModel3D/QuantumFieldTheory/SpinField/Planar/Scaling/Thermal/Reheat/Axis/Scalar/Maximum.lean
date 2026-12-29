module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Support

/-! On the same heated cluster, a maximizing trace has a maximizing
limit law with exact magnetic power. Local trace pulses are used
only at the maximum. Magnetic pulses are used only on a supporting
power, before higher correlations have any dilation law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid (Region line)
open Equator.Rigid.Special.Axis.Margin (wedgeCoordinates)
open Equator.Projection (Pulses)
open UniqueCFT.Modular.Inclusion
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def MagneticPulses (Q : FieldLaw 2) (H : Ground E) : Prop :=
  ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)) (J : JointField 2 E (Fin 2)),
    Reconstructs Q M W ∧ J.Represents W ∧ J.IsRegular ∧ J.adjoint 0 = 0 ∧
    H.vacuum = J.vacuum.val ∧
    ∀ U : Region, IsOpen U → Pulses J (H.net.alg U) (wedgeCoordinates ⁻¹' U)

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C D : ℝ}
    {V : Infrared.cluster P G → Type*} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [∀ x, CompleteSpace (V x)]

structure Experiments (L : TensorFamily (Infrared.cluster P G) D)
    (H : ∀ x, Ground (V x)) : Prop where
  geometry : ∀ x, Nonempty (Spacetime (H x))
  trace : ∀ x : Infrared.cluster P G, (∀ s, L.amplitude (action s x) ≤ L.amplitude x) →
    Nonempty (TracePulse (H x) (L.bound x x.property))
  magnetic : ∀ x : Infrared.cluster P G, ∀ q : ℝ, 1 < q → q < 3/2 → 0 < line x 1 →
    (∀ r > (0:ℝ), line x r ≤ line x 1 * r ^ (-q)) → MagneticPulses x (H x)

theorem Experiments.maximum {L : TensorFamily (Infrared.cluster P G) D}
    {H : ∀ x, Ground (V x)} (X : Experiments L H)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : Infrared.cluster P G ⊆ family S)
    (hQ : Q ∈ Infrared.cluster P G) :
    ∃ R ∈ Infrared.cluster P G, L.amplitude Q ≤ L.amplitude R ∧
      ∃ Δ : ℝ, 1/2 < Δ ∧ Δ < 3/4 ∧ ∀ r > (0:ℝ), profile R r = r ^ (-2*Δ) := by
  have : TopologicalSpace.MetrizableSpace (Infrared.cluster P G) := ho.metrizable
  obtain ⟨B,hB,hmax⟩ := ho.isCompact.exists_isMaxOn ⟨Q,hQ⟩ L.continuous
  have hm (s : ℝ) : L.amplitude (action s B) ≤ L.amplitude B := hmax (ho.invariant hB s)
  obtain ⟨T⟩ := X.trace ⟨B,hB⟩ hm
  obtain ⟨Y⟩ := X.geometry ⟨B,hB⟩
  have hη := ho.strict.gap
  obtain ⟨w⟩ := T.window Y (L.reads hS hg hη hc hC hsub hB (ho.invariant hB)) hm
  have he := w.constant ho hB hm
  obtain ⟨R,hR,s,q,hs,hlo,hhi,hy,hbd⟩ := support hS hg hη hc hC ho hsub hB
  have hin : Tendsto (fun i => action (s i) B) atTop (𝓝[Infrared.cluster P G] R) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,.of_forall fun i => ho.invariant hB (s i)⟩
  have hlim : Tendsto (fun _ : ℕ => L.amplitude B) atTop (𝓝 (L.amplitude R)) := by
    simpa only [Function.comp_def,he] using (L.continuous R hR).tendsto.comp hin
  refine ⟨R,hR,(hmax hQ).trans_eq (tendsto_nhds_unique tendsto_const_nhds hlim),
    q/2,by linarith only [hlo],by linarith only [hhi],?_⟩
  obtain ⟨M,W,J,hM,hW,hJ,ha,hΩ,hl⟩ := X.magnetic ⟨R,hR⟩ q hlo hhi hy hbd
  obtain ⟨Z⟩ := X.geometry ⟨R,hR⟩
  have hp := Z.power hS hg hη hc hC (hsub hR) hM hW hJ ha hΩ hl (one_pos.trans hlo) hy hbd
  intro r hr
  rw [component R hr,hp r hr,← mul_assoc,← component R one_pos,
    (ho.cluster_strict hR).1,one_mul,show -2 * (q / 2) = -q by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
