module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Implementation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Swap.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Future

/-! A local embedding of a magnetic net carries the modular group of the wedge
whose spatial axes are exchanged. The exchange need not act on the embedded
space: a quarter turn of the magnetic net gives duality for this wedge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Rigid.Special.Axis.MagneticNet (LocalEmbedding wedge_duality modular_transport)
open Rigid.Special.Axis.MagneticNet.Shear (Implements)
open Rigid.Special.Axis.MagneticNet.Swap (exchange exchange_apply isOpen_exchange)
open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular UniqueCFT.Modular.Inclusion

theorem region_iff (p : Point) : p ∈ region 0 ↔ 0 < p.1 ∧ 0 < p.2.2 := by
  refine ⟨fun h => ⟨pos_of_mem h,?_⟩,fun h => mem_region_of_bound (M := 0) (fun _ => le_rfl) h.1 h.2⟩
  simpa [UniqueCFT.Geometry.Wedge.cover] using lt_cover h p.2.1

theorem opposite_iff (p : Point) : p ∈ opposite 0 ↔ p.1 < 0 ∧ p.2.2 < 0 := by
  rw [opposite,neg_zero]
  change reflect p ∈ region 0 ↔ _
  rw [region_iff]
  change 0 < -p.1 ∧ 0 < -p.2.2 ↔ _
  rw [neg_pos,neg_pos]

/-- A quarter turn is the exchange of the axes after a reflection. -/
theorem quarter (p : Point) :
    rotate (Real.pi/2) p = exchange (p.1,-p.2.1,p.2.2) := by
  rw [Rigid.Special.Axis.Dilation.rotate_apply,Real.cos_pi_div_two,Real.sin_pi_div_two,exchange_apply]
  simp only [ofSpaceTime,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

private theorem quarter_image {O : Set Point} (h : ∀ p, p ∈ O ↔ (p.1,-p.2.1,p.2.2) ∈ O) :
    rotate (Real.pi/2) '' O = exchange '' O := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,(h p).mp hp,(quarter p).symm⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨_,(h p).mp hp,(quarter _).trans ?_⟩
    simp only [neg_neg]

theorem quarter_region : rotate (Real.pi/2) '' region 0 = exchange '' region 0 :=
  quarter_image fun p => by rw [region_iff,region_iff]

theorem quarter_opposite : rotate (Real.pi/2) '' opposite 0 = exchange '' opposite 0 :=
  quarter_image fun p => by rw [opposite_iff,opposite_iff]

theorem boostAt_conjugate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H} {u : Motion H} (hu : u Ω = Ω)
    (hM : StandardAt M Ω) (r : ℝ) :
    boostAt Ω (conjugate u M) r = u * boostAt Ω M r * u⁻¹ := by
  have h := (standard_conjugate M hu).mpr hM
  rw [boostAt_eq hM,boostAt_eq h]
  exact unitary_covariant hM.1 hM.2 rfl hu h.1 h.2 _

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Ground E} {G : Ground H} {J : E →ₗᵢ[ℂ] H} {T : Translation H} {S : Motion H} {Q : Motion E}

/-- The boost of the exchanged wedge preserves the embedded space and is
there the boost of the turned wedge of the magnetic net. -/
theorem second (h : LocalEmbedding N G J) (K : Kinematics N) (hS : Implements G T exchange S)
    (hs : S * S = 1) (hv : Q N.vacuum = N.vacuum)
    (hQ : ∀ O, IsOpen O → conjugate Q (N.net.alg O) = N.net.alg (rotate (Real.pi/2) '' O))
    (r : ℝ) (x : E) :
    J (Q (boostAt N.vacuum (N.net.cut 0) r x)) =
      (S * boostAt G.vacuum (G.net.cut 0) r * S) (J (Q x)) := by
  have hi : S⁻¹ = S := (eq_inv_of_mul_eq_one_left hs).symm
  have hN : conjugate Q (N.net.cut 0) = N.net.alg (exchange '' region 0) := by
    rw [← quarter_region]
    exact hQ _ (isOpen_region 0)
  have hG : conjugate S (G.net.cut 0) = G.net.alg (exchange '' region 0) :=
    hS.image _ (isOpen_region 0)
  have ha : N.net.cut 0 = N.net.alg (region 0) := rfl
  have hd : (N.net.alg (exchange '' region 0)).commutant = N.net.alg (exchange '' opposite 0) := by
    rw [← hN,conjugate_commutant,wedge_duality K,hQ _ (isOpen_opposite 0),quarter_opposite]
  have hap : G.net.alg (exchange '' opposite 0) ≤ (G.net.alg (exchange '' region 0)).commutant := by
    rw [← hG,conjugate_commutant,← hS.image _ (isOpen_opposite 0)]
    exact conjugate_mono S (G.locality.opposite_le 0)
  have h₁ : StandardAt (N.net.alg (exchange '' region 0)) N.vacuum :=
    hN ▸ (standard_conjugate _ hv).mpr N.base
  have h₂ : StandardAt (G.net.alg (exchange '' region 0)) G.vacuum :=
    hG ▸ (standard_conjugate _ hS.vacuum).mpr G.base
  have hm := (modular_transport h₁ h₂ h.vacuum (h.commutant _ (isOpen_exchange (isOpen_region 0)))
    (fun _ => h.compress_local (isOpen_exchange (isOpen_opposite 0)) hap hd)).1 r (Q x)
  rw [← hN,← hG,boostAt_conjugate hv N.base,boostAt_conjugate hS.vacuum G.base,hi] at hm
  rw [← hm]
  change _ = J (Q (boostAt N.vacuum (N.net.cut 0) r (Q.symm (Q x))))
  rw [Q.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
