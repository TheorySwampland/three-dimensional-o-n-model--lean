module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Representation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison

/-! The maximal trace is tested at its magnetic support law.
The radial tensor there is conserved. Hence every member of the
compact family has zero trace leg, and differentiating its primitive
annihilates each separated positive-time divergence reading. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Interaction Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Stress (magneticExtension)
open Stress.Insertion.Radial (spin)
open Stress.Insertion.Radial.Mirror (Gain)
open Equator.Rigid (line)
open Equator.Projection (Comparison)
open Equator.Projection.Inversion (region)
open UniqueCFT.Modular.Inclusion
open scoped Topology

def Patch (Q : FieldLaw 2) : Prop :=
  ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 → (∀ r > (0:ℝ), profile Q r = r ^ (-2*Δ)) →
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)) (a : Point 2) (U : Set (Point 2)),
      Reconstructs Q M W ∧ U ∈ 𝓝 a ∧ U ⊆ region ∧ Comparison W Δ (line Q 1) region U

def RadialTest (Q : FieldLaw 2) (F : Entries) : Prop :=
  ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 → Scales Q Δ → Conformal (componentKernel Q) Δ →
    (∃ q > (2:ℝ), Gain (spin (magneticExtension (componentKernel Q))) Δ q) ∧
      Nonempty (Representation (magneticExtension (componentKernel Q)) Δ F)

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {η c C D Δ : ℝ}
    {V : Infrared.cluster P G → Type*} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℂ (V x)] [∀ x, CompleteSpace (V x)]

theorem Patch.apply (p : Patch Q)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S)
    (hlo : 1/2 < Δ) (hhi : Δ < 3/4) (hp : ∀ r > (0:ℝ), profile Q r = r ^ (-2*Δ)) :
    Scales Q Δ ∧ Conformal (componentKernel Q) Δ := by
  obtain ⟨_,_,_,_,hm,ha,hd,h⟩ := p Δ hlo hhi hp
  exact word_of_comparison hS hg hη hc hC hQ hlo hhi hp hm ha hd h

variable {L : TensorFamily (Infrared.cluster P G) D}
    {H : ∀ x, Ground (V x)} (X : Experiments L H)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : Infrared.cluster P G ⊆ family S)
    (hp : ∀ R ∈ Infrared.cluster P G, Patch R)
    (hr : ∀ R hR, RadialTest R (L.tensor R hR))

include X hS hg hc hC ho hsub hp hr

theorem Experiments.zero (hQ : Q ∈ Infrared.cluster P G) : L.amplitude Q = 0 := by
  obtain ⟨R,hR,hmax,d,hlo,hhi,hd⟩ := X.maximum hS hg hc hC ho hsub hQ
  obtain ⟨hs,hk⟩ := (hp R hR).apply hS hg ho.strict.gap hc hC (hsub hR) hlo hhi hd
  obtain ⟨⟨q,hq,hg'⟩,⟨v⟩⟩ := hr R hR d hlo hhi hs hk
  have hz := (L.bound R hR).zero_of_conformal v hS (hsub hR) hs (by linarith only [hlo])
    hk hg' hq
  exact le_antisymm (hmax.trans_eq ((L.amplitude_eq hR).trans hz)) (L.nonnegative hQ)

theorem Experiments.vanishes (hQ : Q ∈ Infrared.cluster P G)
    (t : ℝ) (ht : 0 < t) (p : Probe) : divergence (L.tensor Q hQ) t p = 0 := by
  let h := L.bound Q hQ
  have he : h.leg =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hn := L.reads hS hg ho.strict.gap hc hC hsub hQ (ho.invariant hQ)
      (2*s) (mul_pos two_pos hs)
    rw [show 2*s/2 = s by ring,
      X.zero hS hg hc hC ho hsub hp hr (ho.invariant hQ _),mul_zero] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hv : (-3:ℝ) • h.vector t = 0 :=
    (h.leg_deriv ht).unique ((hasDerivAt_const t (0 : (L.chart Q hQ).Space)).congr_of_eventuallyEq he)
  have hw : h.vector t = 0 := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  rw [← (h.property ht).2.2,hw,inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
