module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Frame
import UniqueCFT.Analysis.Modular.Complement
import UniqueCFT.Entropy.WordTransport

/-! A local magnetic embedding transports real vacuum vectors even
for regions with no spacelike complement. In a nonempty region the
symplectic test uses cyclicity on the original side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open MeasureTheory Critical.Rotation
open Equator.Rigid (Region)
open Equator.Rigid.Special.Axis.MagneticNet
open Equator.Rigid.Special.Axis.Vacuum (network)
open Equator.Rigid.Special.Axis.Crossing (InNet)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H}
    (h : LocalEmbedding N G J) {O : Region} {x : E}

include h

private theorem empty_map (hx : x ∈ network N ∅) : J x ∈ network G ∅ := by
  have hs : Cyclic (G.net.alg ∅).commutant G.vacuum :=
    UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono G.base.2
      (UniqueCFT.Entropy.PulseWord.Algebra.anti (G.net.mono (Set.empty_subset _)))
  refine closure_minimal ?_ ((network G ∅).isClosed.preimage J.continuous) hx
  rintro _ ⟨A,hA,ha,rfl⟩
  obtain ⟨B,hB,_,hb,hb'⟩ := h.strong isOpen_empty hs hA
  have hm := (network G ∅).smul_mem (1/2 : ℝ) (split_vacuum hB G.vacuum).1
  rw [← h.vacuum,hb,hb',ha.star_eq,← two_smul ℝ,smul_smul,one_div,
    inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] at hm
  exact hm

theorem network_map (ho : IsOpen O) (hx : x ∈ network N O) : J x ∈ network G O := by
  rcases Set.eq_empty_or_nonempty O with rfl | hn
  · exact empty_map h hx
  have hx' : x ∈ (localSpace (N.net.alg O).commutant N.vacuum).symplComp := by
    rw [localSpace_commutant (N.cyclic O ho hn),ClosedSubmodule.symplComp_symplComp_eq]
    exact hx
  unfold network
  rw [← ClosedSubmodule.symplComp_symplComp_eq (S := localSpace (G.net.alg O) G.vacuum),
    ← localSpace_commutant (G.cyclic O ho hn),ClosedSubmodule.mem_symplComp_iff]
  intro y hy
  have hc : IsClosed {v : H | (⟪v,J x⟫_ℂ).im = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc hy
  rintro _ ⟨B,hB,hself,rfl⟩
  have hs : IsSelfAdjoint (compress J B) := by
    rw [IsSelfAdjoint,← compress_star,hself.star_eq]
  change (⟪B G.vacuum,J x⟫_ℂ).im = 0
  rw [← h.vacuum,← compress_inner]
  exact ClosedSubmodule.mem_symplComp_iff.mp hx' _ (selfAdjoint_mem (h.commutant O ho B hB) hs _)

theorem network_pull (ho : IsOpen O) (hx : J x ∈ (network G O).symplComp) :
    x ∈ (network N O).symplComp := by
  refine ClosedSubmodule.mem_symplComp_iff.mpr fun y hy => ?_
  rw [← J.inner_map_map y x]
  exact ClosedSubmodule.mem_symplComp_iff.mp hx _ (network_map h ho hy)

theorem inNet {σ : Measure EnergyPoint} {V : Lp ℂ 2 σ →ₗᵢ[ℂ] E} (ht : InNet N V) :
    InNet G (J.comp V) :=
  fun O ho f v hf hc hv hs => network_map h ho (ht O ho f v hf hc hv hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
