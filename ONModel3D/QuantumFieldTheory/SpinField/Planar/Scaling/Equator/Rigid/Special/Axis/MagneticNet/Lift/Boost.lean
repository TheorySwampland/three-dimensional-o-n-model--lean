module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Wedge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame
import UniqueCFT.Analysis.Modular.Exchange
import UniqueCFT.Geometry.Pulse.Frame

/-! On regions inside the base wedge, the physical modular motions
transport local magnetic lifts to the geometrically transformed regions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.LocalEmbedding

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H}
    (h : LocalEmbedding N G J) (K : Kinematics N)
    {O : Set Point} {X : E →L[ℂ] E} {Y : H →L[ℂ] H}

include h in
private theorem localize_lift {M : VonNeumannAlgebra H}
    (ho : IsOpen O) (hOM : G.net.alg O ≤ M) (hc : Cyclic M.commutant G.vacuum)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ M) (ha : ∀ x, Y (J x) = J (X x)) :
    Y ∈ G.net.alg O := by
  have hc' := UniqueCFT.Entropy.PulseWord.Algebra.Cyclic.mono hc
    (UniqueCFT.Entropy.PulseWord.Algebra.anti hOM)
  obtain ⟨Z, hZ, _, hact, _⟩ := h.strong ho hc' hx
  have he : Y = Z := eq_of_vacuum hc hy (hOM hZ) (by rw [← h.vacuum, ha, hact])
  rwa [he]

include h K

theorem boost_local {r : ℝ} (hr : 0 < r) (ho : IsOpen O) (hs : O ⊆ region 0)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    (boostAt G.vacuum (G.net.cut 0) r).conjStarAlgEquiv Y ∈ G.net.alg (boost r '' O) ∧
      ∀ x, (boostAt G.vacuum (G.net.cut 0) r).conjStarAlgEquiv Y (J x) =
        J ((boostAt N.vacuum (N.net.cut 0) r).conjStarAlgEquiv X x) := by
  let B := boostAt G.vacuum (G.net.cut 0) r
  let D := boostAt N.vacuum (N.net.cut 0) r
  have hop (x : E) : B (J x) = J (D x) := ((h.boost_mirror K).1 r x).symm
  have hinv (x : E) : B.symm (J x) = J (D.symm x) := by
    apply B.injective
    rw [B.apply_symm_apply, hop, D.apply_symm_apply]
  have ha' (x : E) : B.conjStarAlgEquiv Y (J x) = J (D.conjStarAlgEquiv X x) := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hinv, ha, hop,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  refine ⟨?_, ha'⟩
  have hx' : D.conjStarAlgEquiv X ∈ N.net.alg (boost r '' O) := by
    rw [← K.boost_image r hr O ho, mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact hx
  have hy' : B.conjStarAlgEquiv Y ∈ conjugate B (G.net.cut 0) := by
    rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact G.net.mono hs hy
  have hB : conjugate B (G.net.cut 0) = G.net.cut 0 := by
    dsimp only [B]
    rw [boostAt_eq G.base, automorphism G.base.1 G.base.2]
  have hsub : G.net.alg (boost r '' O) ≤ G.net.cut 0 := by
    apply G.net.mono
    simpa only [boost_region hr, smul_zero] using Set.image_mono (f := boost r) hs
  rw [hB] at hy'
  exact h.localize_lift (Turn.isOpen_boost_image hr ho) hsub G.base.2 hx' hy' ha'

theorem mirror_local (ho : IsOpen O) (hs : O ⊆ region 0)
    (hx : X ∈ N.net.alg O) (hy : Y ∈ G.net.alg O) (ha : ∀ x, Y (J x) = J (X x)) :
    (mirror G.base).push Y ∈ G.net.alg (reflect ⁻¹' O) ∧
      ∀ x, (mirror G.base).push Y (J x) = J ((mirror N.base).push X x) := by
  have hop := (h.boost_mirror K).2
  have ha' (x : E) : (mirror G.base).push Y (J x) = J ((mirror N.base).push X x) := by
    simp only [UniqueCFT.Entropy.PulseWord.Algebra.Conjugation.push_apply]
    rw [hop, ha, hop]
  refine ⟨?_, ha'⟩
  have hx' := (mirror N.base).push_mem_image hx
  rw [K.mirror_image O ho] at hx'
  have hy' := (mirror G.base).push_mem_image (G.net.mono hs hy)
  change (mirror G.base).push Y ∈ (mirror G.base).image (G.net.cut 0) at hy'
  rw [mirror, conjugation_image G.base.1 G.base.2] at hy'
  have hc : Cyclic (G.net.cut 0).commutant.commutant G.vacuum := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact G.base.1
  have hsub : G.net.alg (reflect ⁻¹' O) ≤ (G.net.cut 0).commutant := by
    refine (G.net.mono ?_).trans (G.locality.opposite_le 0)
    simpa only [opposite, neg_zero] using Set.preimage_mono (f := reflect) hs
  exact h.localize_lift (ho.preimage UniqueCFT.Geometry.Pulse.continuous_reflect) hsub hc hx' hy' ha'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.LocalEmbedding
