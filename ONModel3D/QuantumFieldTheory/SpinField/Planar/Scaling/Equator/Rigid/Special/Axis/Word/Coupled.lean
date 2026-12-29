module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Readings
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sector.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Gram
import Mathlib.Tactic.Linarith

/-! The external insertion in the two possible positions is read on one
physical algebra. The auxiliary Wightman realization can then be discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Vacuum (moment pairing Word reverseAdjoint reverseAdjoint_reverseAdjoint)
open UniqueCFT.Modular.Inclusion Collision NonGaussian
open MeasureTheory Margin Vacuum
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Projection (leg Inside phaseFactor)
open Projection.Inversion (region future)
open Transfer (past)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {G : Ground E} {σ : Measure EnergyPoint} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    {A : JointField 2 Y (Fin 2)} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

def pair (W : JointDistribution 2 (Fin 2)) (w : Word 2 (Fin 2)) (f : RealTest) : ℂ × ℂ :=
  (moment W ((0, JointField.complexify f) :: w),
    moment W (w ++ [(0, JointField.complexify f)]))

def Coupled (G : Ground E) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E) (W : JointDistribution 2 (Fin 2)) : Prop :=
  ∀ w, JointField.IsLocalWord region w → ∀ f : RealTest, HasCompactSupport ⇑f →
    pair W w f ∈ readings (G.net.alg (wedgeCoordinates '' past 1)) G.vacuum (J (spectralLeg σ f))

theorem Coupled.matches (h : Coupled G J W) (hr : A.IsRegular)
    (had : ∀ i, A.adjoint i = i) (hw : A.Represents W) : Matches G J A := by
  intro w hloc f hf
  have he : leg A 0 f = A.vector [(0, JointField.complexify f)] := by
    simp only [leg, Projection.field, JointField.vector, JointField.word, List.map_singleton,
      List.prod_singleton]
  have hc : JointField.conjugate (JointField.complexify f) = JointField.complexify f := by
    ext x
    exact Complex.conj_ofReal (f x)
  have ha : A.starWord w = reverseAdjoint w := by
    simp only [JointField.starWord, reverseAdjoint, had]
    rfl
  have hu : reverseAdjoint [((0 : Fin 2), JointField.complexify f)] =
      [(0, JointField.complexify f)] := by
    simp only [reverseAdjoint, List.reverse_singleton, List.map_singleton,
      Critical.Vacuum.adjointLetter,hc]
  rw [he,ha,← Projection.Reeh.pairing_vector hr had hw,
    ← Projection.Reeh.pairing_vector hr had hw,pairing,pairing,reverseAdjoint_reverseAdjoint,hu]
  exact h w hloc f hf

theorem Coupled.comparison {ν : State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {q : ℝ} (hc : Coupled G J W)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (h : Law (spatial Q) σ) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q))
    (hf : ∀ F : RealTest, Inside future F → phaseFactor (q/2) • J (spectralLeg σ F) ∈
      (network G (wedgeCoordinates '' past 1)).symplComp) :
    Projection.Comparison W (q/2) (line Q 1) region region := by
  obtain ⟨H,hE,hI,hC,A,hr,ha,hl,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  have hd := fun r hr => le_of_eq (hline r hr)
  obtain ⟨hdense,hclose⟩ := realWindows_cluster hν hS hp hQ h hq hy hd
  have hdif (x y : Point 2) (hxy : x ≠ y) := Reading.pair_difference hν hS hp hQ hxy
  have hk := (Projection.intrinsic hM).1
  obtain ⟨V,hV⟩ := Reading.realize hM.2.2.1 hk hdif h hw hr (ha 0)
    (energy_marginal hν hS hp hQ h) hq (capped hν hS hp hQ hy hd)
  have hm (u : RealTest) (hu : HasCompactSupport ⇑u) :=
    Reading.read_mem hM.2.2.1 hk hdif h (windowOf_smooth u) (windowOf_compact hu)
  have ht := Angle.pair hν hS hp hQ hq h₂ hline hM hw hr (ha 0)
  have hs := Transfer.region_standard_of_ordered
    (fun _ _ => spectralLeg_ordered hV hm ht) hdense hclose
  let S₀ := Transfer.spectralSector hV hm (hclose region) hs
  obtain ⟨θ,hθ,htr⟩ := magnetic_time_reversal hM hr hw ha
  exact Transfer.comparison_of_future_trials S₀ ht hr hl ha hw (by linarith only [hq])
    hθ ((hc.matches hr ha hw).orthogonal hf) htr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
