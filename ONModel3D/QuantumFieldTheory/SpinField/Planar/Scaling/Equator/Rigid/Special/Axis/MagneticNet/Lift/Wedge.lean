module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Graph
import UniqueCFT.Entropy.WordTransport

/-! Wedge compression uses duality only in the magnetic net.
The ambient net is required to be local and cyclic on open sets. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The weak commutant test is imposed before any wedge comparison. -/
structure LocalEmbedding (N : Ground E) (G : Ground H) (J : E →ₗᵢ[ℂ] H) : Prop where
  vacuum : J N.vacuum = G.vacuum
  commutant : ∀ O, IsOpen O →
    ∀ B ∈ (G.net.alg O).commutant, compress J B ∈ (N.net.alg O).commutant

variable {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H} {O V : Set Point}

theorem wedge_duality (K : Kinematics N) :
    (N.net.cut 0).commutant = N.net.alg (opposite 0) := by
  have he : (mirror N.base).image (N.net.cut 0) = (N.net.cut 0).commutant :=
    conjugation_image N.base.1 N.base.2
  rw [← he, opposite, neg_zero]
  exact K.mirror_image _ (isOpen_region 0)

namespace LocalEmbedding

theorem strong (h : LocalEmbedding N G J) (ho : IsOpen O)
    (hc : Cyclic (G.net.alg O).commutant G.vacuum)
    {X : E →L[ℂ] E} (hx : X ∈ N.net.alg O) :
    ∃ Y ∈ G.net.alg O, ‖Y‖ = ‖X‖ ∧ (∀ x, Y (J x) = J (X x)) ∧
      (∀ x, star Y (J x) = J (star X x)) := by
  rw [← h.vacuum] at hc
  exact strong_lift hc fun B hB =>
    VonNeumannAlgebra.mem_commutant_iff.mp (h.commutant _ ho _ hB) _ hx

theorem compress_local (h : LocalEmbedding N G J) (hv : IsOpen V)
    (hap : G.net.alg V ≤ (G.net.alg O).commutant)
    (hd : (N.net.alg O).commutant = N.net.alg V)
    {B : H →L[ℂ] H} (hb : B ∈ G.net.alg O) :
    compress J B ∈ N.net.alg O := by
  have hc := h.commutant _ hv B (Apart.symm hap hb)
  rwa [← hd, VonNeumannAlgebra.commutant_commutant] at hc

theorem compress_wedge (h : LocalEmbedding N G J) (K : Kinematics N)
    {B : H →L[ℂ] H} (hb : B ∈ G.net.cut 0) : compress J B ∈ N.net.cut 0 :=
  h.compress_local (isOpen_opposite 0) (G.locality.opposite_le 0) (wedge_duality K) hb

theorem boost_mirror (h : LocalEmbedding N G J) (K : Kinematics N) :
    (∀ r x, J (boostAt N.vacuum (N.net.cut 0) r x) =
      boostAt G.vacuum (G.net.cut 0) r (J x)) ∧
    ∀ x, (mirror G.base).act (J x) = J ((mirror N.base).act x) :=
  modular_transport N.base G.base h.vacuum (h.commutant _ (isOpen_region 0))
    (fun _ => h.compress_wedge K)

end LocalEmbedding
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
