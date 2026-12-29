module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Axis

/-! The transverse translations preserve the vacuum wedge pair. Together
with the two null axes, this gives modular covariance of all translations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H}

private theorem transverse_cut (ht : T.Covariant G.net.alg) (s : ℝ) :
    conjugate (translation T (0,s,0)) (G.net.cut 0) = G.net.cut 0 := by
  have hi : translation T (0,-s,0) = (translation T (0,s,0))⁻¹ := by
    apply LinearIsometryEquiv.ext
    intro x
    change T.op (0,-s,0) x = T.op (-(0,s,0)) x
    simp
  have hback := half ht (0,-s,0) le_rfl le_rfl
  rw [hi, conjugate_le, inv_inv] at hback
  exact le_antisymm (half ht (0,s,0) le_rfl le_rfl) hback

/-- Modular motions and reflection commute with the transverse translations. -/
theorem transverse (ht : T.Covariant G.net.alg)
    (hv : ∀ p, T.op p G.vacuum = G.vacuum) (s : ℝ) :
    (∀ r x, boostAt G.vacuum (G.net.cut 0) r (T.op (0,s,0) x) =
      T.op (0,s,0) (boostAt G.vacuum (G.net.cut 0) r x)) ∧
    (∀ x, (mirror G.base).act (T.op (0,s,0) x) =
      T.op (0,s,0) ((mirror G.base).act x)) := by
  let U := translation T (0,s,0)
  have hcut : conjugate U (G.net.cut 0) = G.net.cut 0 := transverse_cut ht s
  have hcompress (B : H →L[ℂ] H) :
      compress U.toLinearIsometry B = U.conjStarAlgEquiv.symm B := by
    rw [compress, show U.toLinearIsometry.toContinuousLinearMap = (U : H →L[ℂ] H) from rfl,
      U.adjoint_eq_symm]
    rfl
  have htransport := modular_transport (J := U.toLinearIsometry) G.base G.base (hv (0,s,0))
    (fun B hB => by
      rw [hcompress, ← mem_conjugate, ← conjugate_commutant, hcut]
      exact hB)
    (fun B hB => by
      rw [hcompress, ← mem_conjugate, hcut]
      exact hB)
  exact ⟨fun r x => (htransport.1 r x).symm, htransport.2⟩

/-- The base-wedge modular motion and reflection act on the full
translation group by the geometric boost and wedge reflection. -/
theorem translate (ht : T.Covariant G.net.alg)
    (hv : ∀ p, T.op p G.vacuum = G.vacuum) (h : Spectrum T) :
    (∀ r > 0, ∀ p x, boostAt G.vacuum (G.net.cut 0) r (T.op p x) =
      T.op (boost r p) (boostAt G.vacuum (G.net.cut 0) r x)) ∧
    (∀ p x, (mirror G.base).act (T.op p x) =
      T.op (reflect p) ((mirror G.base).act x)) := by
  have hsplit (u s w : ℝ) : (u,s,w) = (u,0,0) + (0,s,0) + (0,0,w) := by simp
  constructor
  · rintro r hr ⟨u,s,w⟩ x
    have hb : boost r (u,s,w) = (u/r,0,0) + (0,s,0) + (0,0,r*w) := by simp [boost]
    rw [hb, hsplit u s w]
    simp only [T.add, mul_apply_eq_comp]
    rw [(minus ht hv h).1 r hr, (transverse ht hv s).1, (plus ht hv h).1 r hr]
  · rintro ⟨u,s,w⟩ x
    have hb : reflect (u,s,w) = (-u,0,0) + (0,s,0) + (0,0,-w) := by simp [reflect]
    rw [hb, hsplit u s w]
    simp only [T.add, mul_apply_eq_comp]
    rw [(minus ht hv h).2, (transverse ht hv s).2, (plus ht hv h).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
