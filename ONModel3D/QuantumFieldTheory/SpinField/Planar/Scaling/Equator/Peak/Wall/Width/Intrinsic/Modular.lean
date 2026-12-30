module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Graph
public import UniqueCFT.Entropy.Planar.Equivalence
public import UniqueCFT.Entropy.Pulse.Net
public import UniqueCFT.Conformal.Modular.Table.Translation
import UniqueCFT.Geometry.Pulse.FlatChannel

/-! A vacuum isomorphism of the plane nets intertwines the modular motions
of axis wedges with every spatial base point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Rigid.Special.Axis.MagneticNet (compress modular_transport)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (above develop develop_above_plane)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Entropy.Planar (represent mem_represent represent_commutant represent_trans represent_symm)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {U : H ≃ₗᵢ[ℂ] K}

/-- Covariance of modular motions under a vacuum preserving change of Hilbert space. -/
theorem represent_boost {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {Ω : H} {Ψ : K}
    (ha : StandardAt A Ω) (hb : StandardAt B Ψ) (hu : U Ω = Ψ) (he : represent U A = B) :
    ∀ r x, U (boostAt Ω A r x) = boostAt Ψ B r (U x) := by
  have hc (L : K →L[ℂ] K) : compress U.toLinearIsometry L = U.conjStarAlgEquiv.symm L := by
    rw [compress, show U.toLinearIsometry.toContinuousLinearMap = (U : H →L[ℂ] K) from rfl,
      U.adjoint_eq_symm]
    rfl
  exact (modular_transport (J := U.toLinearIsometry) ha hb hu
    (fun L hL => by rw [hc, ← mem_represent, ← represent_commutant, he]; exact hL)
    (fun L hL => by rw [hc, ← mem_represent, he]; exact hL)).1

variable {G : Ground H} {G' : Ground K} {T : Translation H} {T' : Translation K}

private theorem axis_plane (ht : T.Covariant G.net.alg) (s : ℝ) :
    represent (translation T (s,0,s)) (G.net.cut 0) = planeNet G.net (above s) := by
  have ho : IsOpen (above s) := isOpen_lt continuous_const Complex.continuous_im
  change conjugate (translation T (s,0,s)) (G.net.alg (region 0)) = _
  rw [translate_eq ht, planeNet_open _ ho]
  apply congrArg G.net.alg
  rw [develop_above_plane, show (0 : Profile) = UniqueCFT.Geometry.Wedge.const 0 from rfl, region_const]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨lt_add_of_pos_left _ hq.1, lt_add_of_pos_left _ hq.2⟩
  · intro hp
    exact ⟨p - (s,0,s), ⟨sub_pos.mpr hp.1, sub_pos.mpr hp.2⟩, sub_add_cancel _ _⟩

/-- Agreement at the translated half-plane compares boosts about its edge. -/
theorem axis_boost (ht : T.Covariant G.net.alg) (ht' : T'.Covariant G'.net.alg)
    (hv : ∀ p, T.op p G.vacuum = G.vacuum) (hv' : ∀ p, T'.op p G'.vacuum = G'.vacuum)
    (hu : U G.vacuum = G'.vacuum)
    (he : ∀ X : Set ℂ, IsOpen X → represent U (planeNet G.net X) = planeNet G'.net X)
    (s r : ℝ) (x : H) :
    let p : Point := (s,0,s)
    T'.op (-p) (U (T.op p (boostAt G.vacuum (G.net.cut 0) r x))) =
      boostAt G'.vacuum (G'.net.cut 0) r (T'.op (-p) (U (T.op p x))) := by
  let p : Point := (s,0,s)
  let W := (translation T p).trans (U.trans (translation T' p).symm)
  have hw : W G.vacuum = G'.vacuum := by
    change T'.op (-p) (U (T.op p G.vacuum)) = _
    rw [hv, hu, hv']
  have ho : IsOpen (above s) := isOpen_lt continuous_const Complex.continuous_im
  have hm : represent W (G.net.cut 0) = G'.net.cut 0 := by
    unfold W p
    rw [← represent_trans, ← represent_trans, axis_plane ht, he _ ho,
      ← axis_plane ht', represent_symm]
  exact represent_boost G.base G'.base hw hm r x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
