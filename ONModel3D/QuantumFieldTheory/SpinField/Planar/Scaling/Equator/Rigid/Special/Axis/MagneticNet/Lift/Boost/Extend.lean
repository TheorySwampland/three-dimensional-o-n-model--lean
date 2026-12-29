module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Boost.Bounded
import UniqueCFT.Analysis.Modular.Exchange
import UniqueCFT.Entropy.WordTransport

/-! Local generation of the magnetic net extends a containment of
bounded-region lifts to all lifts on the receiving open region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.LocalEmbedding

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (meet anti)
open scoped Pointwise

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H}
    {O O' : Set Point} {X : E →L[ℂ] E} {Y : H →L[ℂ] H}

theorem lift_mem_of_bounded (h : LocalEmbedding N G J)
    (ho : IsOpen O) (hs : Cyclic (G.net.alg O).commutant G.vacuum)
    (R : VonNeumannAlgebra H)
    (hb : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → U ⊆ O →
      ∀ A ∈ N.net.alg U, ∀ B ∈ G.net.alg U, (∀ x, B (J x) = J (A x)) → B ∈ R)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    Y ∈ R := by
  let M := meet (G.net.alg O) R
  have hMO : M ≤ G.net.alg O := fun _ hB => hB.1
  have hc := UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono hs (anti hMO)
  have hcomm (B : H →L[ℂ] H) (hB : B ∈ M.commutant) : Commute X (compress J B) := by
    let S : Set (E →L[ℂ] E) := {compress J B}
    let C : VonNeumannAlgebra E :=
      { toStarSubalgebra := StarSubalgebra.centralizer ℂ S
        centralizer_centralizer' := by simp }
    have hle : N.net.alg O ≤ C := by
      apply N.net.generate O C ho
      intro p hp
      obtain ⟨δ,hδ,hδO⟩ := Metric.isOpen_iff.mp ho p hp
      let U := Metric.ball p δ
      refine ⟨U, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
      intro A hA
      have hc' := UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono hs
        (anti (G.net.mono hδO))
      obtain ⟨W,hW,_,hw,hstar⟩ := h.strong Metric.isOpen_ball hc' hA
      have hWM : W ∈ M :=
        ⟨G.net.mono hδO hW, hb U Metric.isOpen_ball Metric.isBounded_ball hδO A hA W hW hw⟩
      change A ∈ StarSubalgebra.centralizer ℂ S
      rw [StarSubalgebra.mem_centralizer_iff]
      intro F hF
      have hEq : F = compress J B := hF
      subst F
      refine ⟨(compress_commutes hw hstar (VonNeumannAlgebra.mem_commutant_iff.mp hB W hWM)).symm.eq, ?_⟩
      rw [← compress_star]
      exact (compress_commutes hw hstar
        (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hB) W hWM)).symm.eq
    have hXC : X ∈ StarSubalgebra.centralizer ℂ S := hle hx
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp hXC (compress J B) (by simp [S])).1.symm
  have hc' : Cyclic M.commutant (J N.vacuum) := by rwa [h.vacuum]
  obtain ⟨Z,hZ,_,hz,_⟩ := strong_lift hc' hcomm
  have he : Y = Z := eq_of_vacuum hs hy (hMO hZ) (by rw [← h.vacuum, ha, hz])
  rw [he]
  exact hZ.2

theorem extend_lift (h : LocalEmbedding N G J)
    (ho : IsOpen O) (hs : Cyclic (G.net.alg O).commutant G.vacuum) (V : Motion H)
    (hb : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → U ⊆ O →
      ∀ A ∈ N.net.alg U, ∀ B ∈ G.net.alg U, (∀ x, B (J x) = J (A x)) →
        V.conjStarAlgEquiv B ∈ G.net.alg O')
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    V.conjStarAlgEquiv Y ∈ G.net.alg O' := by
  change Y ∈ conjugate V⁻¹ (G.net.alg O')
  exact h.lift_mem_of_bounded ho hs _ hb hx hy ha

theorem extend_boost (h : LocalEmbedding N G J) (K : Kinematics N) {r : ℝ} (hr : 0 < r)
    {Tm : Translation E} {Th : Translation H}
    (htm : Tm.Covariant N.net.alg) (hth : Th.Covariant G.net.alg)
    (hJ : ∀ t : ℝ, ∀ x, J (Tm.op (t,0,t) x) = Th.op (t,0,t) (J x))
    (hB : ∀ p x, boostAt G.vacuum (G.net.cut 0) r (Th.op p x) =
      Th.op (boost r p) (boostAt G.vacuum (G.net.cut 0) r x))
    (ho : IsOpen O) (hs : Cyclic (G.net.alg O).commutant G.vacuum)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    (boostAt G.vacuum (G.net.cut 0) r).conjStarAlgEquiv Y ∈ G.net.alg (boost r '' O) := by
  refine h.extend_lift ho hs _ (fun U hu hb hU A hA B hY hab => ?_) hx hy ha
  exact G.net.mono (Set.image_mono hU) (h.boost_bounded K hr htm hth hJ hB hu hb hA hY hab).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.LocalEmbedding
