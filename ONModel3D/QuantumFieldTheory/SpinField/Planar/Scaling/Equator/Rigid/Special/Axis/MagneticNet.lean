module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
import UniqueCFT.Entropy.Planar.Net
import UniqueCFT.Field.Spectrum.Cone

/-! The two magnetic components generate a causal net in the given
Wightman vacuum. Local generation uses the weak commutant identity
on an open cover, followed by the entire series for each pulse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open Projection (Pulses Inside exterior)
open Projection.Entire (System Letter)
open Projection.Gevrey (windows tests)
open Margin (wedgeCoordinates)
open UniqueCFT.Geometry
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {P : Set RealTest}
    {W : JointDistribution 2 (Fin 2)} {D : Set (Point 2)} {M : VonNeumannAlgebra E}

theorem algebra_le (S : System J P) :
    S.algebra D ≤ M ↔ ∀ p : Letter P, Inside D p.2.val → ∀ t, S.pulse p t ∈ M := by
  refine ⟨fun h _ hp t => h (S.pulse_mem hp t), fun h => ?_⟩
  apply (UniqueCFT.Entropy.Planar.algebra_le (S := fun _ => S.generators D) (A := ∅)).mpr
  rintro _ ⟨p,hp,t,rfl⟩
  exact h p hp t

theorem algebra_mono (S : System J P) : Monotone S.algebra := by
  intro D V h
  exact (algebra_le S).mpr fun _ hp t => S.pulse_mem ⟨hp.1,hp.2.trans h⟩ t

theorem algebra_le_of_cover (S : System J P)
    (h : ∀ x ∈ D, ∃ U : Set (Point 2), IsOpen U ∧ x ∈ U ∧ Pulses J M U) :
    S.algebra D ≤ M :=
  (algebra_le S).mpr fun p hp => Margin.pulse_mem_of_weak S p
    (Transfer.weak_of_open_cover S.regular h hp p.1)

theorem system (hr : J.IsRegular) (ha : ∀ i, J.adjoint i = i)
    (hw : J.Represents W) (hW : IsWightmanMultiplet W) (hg : Projection.Entire.Growth W (windows (5/4))) :
    System J (windows (5/4)) :=
  ⟨hr,ha,(tests (by norm_num : (1:ℝ) < 5/4) isOpen_univ).total
    (Filter.univ_mem : (univ : Set (Point 2)) ∈ 𝓝 0) hr ha hw hW,hg.series hr ha hw⟩

variable (S : System J (windows (5/4)))

def net : Wedge.Net E where
  alg O := S.algebra (wedgeCoordinates ⁻¹' O)
  mono := fun _ _ h => algebra_mono S (preimage_mono h)
  generate O B _ h := by
    apply algebra_le_of_cover S
    intro x hx
    obtain ⟨V,hv,hy,hB⟩ := h (wedgeCoordinates x) hx
    have ho := hv.preimage wedgeCoordinates.continuous
    refine ⟨_,ho,hy,S.pulses_of_mem (tests (by norm_num) ho) ?_⟩
    exact fun _ hp t => hB (S.pulse_mem hp t)

theorem pulses (O : Region) (ho : IsOpen O) :
    Pulses J ((net S).alg O) (wedgeCoordinates ⁻¹' O) :=
  S.pulses (tests (by norm_num) (ho.preimage wedgeCoordinates.continuous))

theorem locality (hl : J.IsLocal) : Wedge.Local (net S).alg := by
  intro U V _ _ hs
  have h : wedgeCoordinates ⁻¹' V ⊆ exterior (wedgeCoordinates ⁻¹' U) := by
    intro y hy x hx
    have he := (Wedge.spacelike_iff (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)).mp
      (hs _ hx _ hy)
    rw [Minkowski.Spacelike,UniqueCFT.GNS.Spectrum.square_eq,Fin.sum_univ_two]
    rw [add_comm,← sub_eq_add_neg]
    exact sub_pos.mpr he
  exact (algebra_le S).mpr fun _ hp => S.exterior_mem hl h hp

def ground (hl : J.IsLocal) (hw : J.Represents W) (hW : IsWightmanMultiplet W) : Ground E where
  net := net S
  vacuum := J.vacuum.val
  cyclic O ho hn := by
    obtain ⟨p,hp⟩ := hn
    obtain ⟨x,rfl⟩ := wedgeCoordinates.surjective p
    exact Projection.Reeh.cyclic S.regular S.adjoint hw hW (pulses S O ho)
      ((ho.preimage wedgeCoordinates.continuous).mem_nhds (show x ∈ wedgeCoordinates ⁻¹' O from hp))
  locality := locality S hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
