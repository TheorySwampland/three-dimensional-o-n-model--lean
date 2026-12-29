module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Boost.Basis
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
import UniqueCFT.Geometry.Pulse.Frame

/-! Extending centered disk inclusions for the modular mirror to arbitrary open regions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror

open Set Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (develop isOpen_develop continuous_reflect reflect_twice)
open UniqueCFT.Modular.Inclusion (Ground mirror)
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

private theorem reflect_add (p q : Point) : reflect (p + q) = reflect p + reflect q := by
  simp [reflect, add_comm]

private theorem reflect_neg (p : Point) : reflect (-p) = -reflect p := by
  simp [reflect]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem push_act (C : Conjugation H) (T : Translation H)
    (hC : ∀ p x, C.act (T.op p x) = T.op (reflect p) (C.act x))
    (a : Point) (Y : H →L[ℂ] H) :
    C.push (T.act a Y) = T.act (reflect a) (C.push Y) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.act.surjective x
  simp only [Conjugation.push_apply, C.twice, Translation.act, mul_apply_eq_comp]
  rw [hC a, ← reflect_neg a, ← hC (-a), C.twice]

private theorem image_translate (G : Ground H) (T : Translation H) (ht : T.Covariant G.net.alg)
    (C : Conjugation H) (hC : ∀ p x, C.act (T.op p x) = T.op (reflect p) (C.act x))
    (a : Point) (V : Set Point) :
    C.image (G.net.alg ((fun x => x + a) '' V)) =
      conjugate (translation T (reflect a)) (C.image (G.net.alg V)) := by
  rw [← translate_eq ht a V]
  apply VonNeumannAlgebra.ext
  intro X
  rw [C.mem_image, mem_conjugate, mem_conjugate, C.mem_image]
  have hact (b : Point) (Y : H →L[ℂ] H) :
      (translation T b).conjStarAlgEquiv.symm Y = T.act (-b) Y := by
    change T.op (-b) * Y * T.op b = T.act (-b) Y
    rw [Translation.act, neg_neg]
  rw [hact, hact, push_act C T hC, reflect_neg, reflect_twice]

theorem image_le_of_basis (G : Ground H) (T : Translation H) (ht : T.Covariant G.net.alg)
    (hC : ∀ p x, (mirror G.base).act (T.op p x) = T.op (reflect p) ((mirror G.base).act x))
    (hsmall : ∀ {d D : ℝ}, 0 < d → d < D →
      (mirror G.base).image (G.net.alg (reflect ⁻¹' develop (ball 0 d))) ≤
        G.net.alg (develop (ball 0 D)))
    (U : Set Point) (ho : IsOpen U) :
    (mirror G.base).image (G.net.alg U) ≤ G.net.alg (reflect ⁻¹' U) := by
  let C := mirror G.base
  suffices h : G.net.alg U ≤ C.image (G.net.alg (reflect ⁻¹' U)) by
    simpa only [C.image_twice] using C.image_mono h
  refine G.net.generate U _ ho fun p hp => ?_
  have hp' : reflect p ∈ reflect ⁻¹' U := by
    simpa only [mem_preimage, reflect_twice] using hp
  obtain ⟨q, d, D, hd, hdD, hpq, hsub⟩ :=
    Boost.develop_basis hp' (ho.preimage continuous_reflect)
  let a := reflect q
  have ha : reflect a = q := reflect_twice q
  let S := reflect ⁻¹' develop (ball 0 d)
  refine ⟨(fun x => x + a) '' S,
    (Homeomorph.addRight a).isOpenMap S ((isOpen_develop isOpen_ball).preimage continuous_reflect),
    ?_, ?_⟩
  · obtain ⟨y, hy, hyq⟩ := hpq
    refine ⟨reflect y, ?_, ?_⟩
    · simpa only [S, mem_preimage, reflect_twice] using hy
    · apply (Function.LeftInverse.injective reflect_twice)
      rw [reflect_add, reflect_twice, ha]
      exact hyq
  · suffices h :
        C.image (G.net.alg ((fun x => x + a) '' S)) ≤ G.net.alg (reflect ⁻¹' U) by
      simpa only [C.image_twice] using C.image_mono h
    calc
      C.image (G.net.alg ((fun x => x + a) '' S)) =
          conjugate (translation T (reflect a)) (C.image (G.net.alg S)) :=
        image_translate G T ht C hC a S
      _ ≤ conjugate (translation T (reflect a)) (G.net.alg (develop (ball 0 D))) :=
        conjugate_mono _ (hsmall hd hdD)
      _ ≤ G.net.alg (reflect ⁻¹' U) := by
        rw [translate_eq ht, ha]
        exact G.net.mono hsub

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Mirror
end
