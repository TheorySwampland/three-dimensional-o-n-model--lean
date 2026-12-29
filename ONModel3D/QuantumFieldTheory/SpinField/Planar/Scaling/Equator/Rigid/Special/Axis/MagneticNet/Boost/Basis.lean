module

public import UniqueCFT.Conformal.Modular.Table.Translation
public import UniqueCFT.Geometry.Pulse.DevelopBasis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame

/-! Translated disk developments form an open basis for extending boost inclusions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost

open Set Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane develop plane_develop exists_small_image_develop isOpen_develop)
open UniqueCFT.Modular.Table (translation translate_eq)

theorem develop_basis {U : Set Point} {p : Point} (hp : p ∈ U) (ho : IsOpen U) :
    ∃ (q : Point) (r R : ℝ), 0 < r ∧ r < R ∧
      p ∈ (fun x => x + q) '' develop (ball 0 r) ∧
      (fun x => x + q) '' develop (ball 0 R) ⊆ U := by
  have hzero : plane (0 : ℂ) = 0 := by simp [plane]
  obtain ⟨R, hR, hsub⟩ := exists_small_image_develop (z := 0)
    (f := fun x => x + p) (continuous_id.add continuous_const) ho
    (by simpa only [hzero, zero_add] using hp)
  refine ⟨p, R / 2, R, half_pos hR, half_lt_self hR, ⟨plane 0, ?_, ?_⟩, hsub⟩
  · have hz : 0 ∈ plane ⁻¹' develop (ball 0 (R / 2)) := by
      rw [plane_develop]
      exact mem_ball_self (half_pos hR)
    exact hz
  · simp only [hzero, zero_add]

private theorem boost_add (r : ℝ) (p q : Point) :
    boost r (p + q) = boost r p + boost r q := by
  simp [boost, add_div, mul_add]

private theorem boost_right_inv {r : ℝ} (hr : 0 < r) (p : Point) :
    boost r (boost r⁻¹ p) = p := by
  simpa only [inv_inv] using boost_inv (inv_pos.mpr hr) p

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem image_le_of_basis (N : Net H) (T : Translation H) (ht : T.Covariant N.alg)
    (B : Motion H) {r : ℝ} (hr : 0 < r)
    (hb : ∀ p x, B (T.op p x) = T.op (boost r p) (B x))
    (hsmall : ∀ {d D : ℝ}, 0 < d → d < D →
      conjugate B (N.alg (boost r ⁻¹' develop (ball 0 d))) ≤ N.alg (develop (ball 0 D)))
    (U : Set Point) (ho : IsOpen U) : conjugate B (N.alg U) ≤ N.alg (boost r '' U) := by
  have hBT (a : Point) :
      B * translation T a = translation T (boost r a) * B := by
    ext x
    exact hb a x
  apply conjugate_le.mpr
  refine N.generate U _ ho fun p hp => ?_
  obtain ⟨q, d, D, hd, hdD, hpq, hsub⟩ :=
    develop_basis (mem_image_of_mem (boost r) hp) (Turn.isOpen_boost_image hr ho)
  let a := boost r⁻¹ q
  have ha : boost r a = q := boost_right_inv hr q
  let S := boost r ⁻¹' develop (ball 0 d)
  refine ⟨(fun x => x + a) '' S,
    (Homeomorph.addRight a).isOpenMap S ((isOpen_develop isOpen_ball).preimage (continuous_boost r)),
    ?_, conjugate_le.mp ?_⟩
  · obtain ⟨y, hy, hyq⟩ := hpq
    refine ⟨boost r⁻¹ y, ?_, ?_⟩
    · change boost r (boost r⁻¹ y) ∈ develop (ball 0 d)
      rwa [boost_right_inv hr]
    · apply (Function.LeftInverse.injective (boost_inv hr))
      rw [boost_add, boost_right_inv hr, ha]
      exact hyq
  · calc
      conjugate B (N.alg ((fun x => x + a) '' S)) =
          conjugate (translation T (boost r a)) (conjugate B (N.alg S)) := by
        rw [← translate_eq ht a S, ← conjugate_mul, hBT, conjugate_mul]
      _ ≤ conjugate (translation T (boost r a)) (N.alg (develop (ball 0 D))) :=
        conjugate_mono _ (hsmall hd hdD)
      _ ≤ N.alg (boost r '' U) := by
        rw [translate_eq ht, ha]
        exact N.mono hsub

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost
end
