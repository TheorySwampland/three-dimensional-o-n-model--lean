module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Motion

/-! The neighborhood form of covariance composes for unitary and
antiunitary maps. A rotation and a pair of boosts can therefore change
the section on which an inversion is tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open UniqueCFT.Geometry.Wedge (mem_conjugate)
open Set

/-- Every open neighborhood of q receives the algebra of some
open neighborhood of p under the given transformation. -/
def Carries (G : Ground H) (F : VonNeumannAlgebra H → VonNeumannAlgebra H)
    (p q : Point) : Prop :=
  ∀ B : Set Point, IsOpen B → q ∈ B →
    ∃ A : Set Point, IsOpen A ∧ p ∈ A ∧ F (G.net.alg A) ≤ G.net.alg B

namespace Carries

theorem covariant {f : Point → Point} (hc : Continuous f)
    (hf : ∀ A, IsOpen A → conjugate U (G.net.alg A) = G.net.alg (f '' A)) (p : Point) :
    Carries G (conjugate U) p (f p) := by
  intro B ho hb
  refine ⟨f ⁻¹' B,ho.preimage hc,hb,?_⟩
  rw [hf _ (ho.preimage hc)]
  exact G.net.mono (image_preimage_subset _ _)

theorem mul (hg : Carries G (conjugate W) q x) (hf : Carries G (conjugate U) p q) :
    Carries G (conjugate (W * U)) p x := by
  intro B ho hb
  obtain ⟨C,hC,hq,hg'⟩ := hg _ ho hb
  obtain ⟨A,hA,hp,hf'⟩ := hf _ hC hq
  refine ⟨A,hA,hp,?_⟩
  rw [conjugate_mul]
  exact (conjugate_mono _ hf').trans hg'

private theorem intertwine (he : ∀ v, J.act (U v) = W (J.act v)) (M : VonNeumannAlgebra H) :
    J.image (conjugate U M) = conjugate W (J.image M) := by
  refine VonNeumannAlgebra.ext fun X => ?_
  rw [J.mem_image,mem_conjugate,mem_conjugate,J.mem_image]
  have hm : U.conjStarAlgEquiv.symm (J.push X) = J.push (W.conjStarAlgEquiv.symm X) := by
    refine ContinuousLinearMap.ext fun v => U.injective ?_
    change U (U.symm (J.act (X (J.act (U v))))) = U (J.act (W.symm (X (W (J.act v)))))
    rw [U.apply_symm_apply,he]
    apply J.act.injective
    rw [J.twice,he,J.twice,W.apply_symm_apply]
  rw [hm]

theorem reflected (h₁ : Carries G J.image p x) (h₂ : Carries G (conjugate U) x y)
    (h₃ : Carries G J.image y q) : Carries G (conjugate (turn J U)) p q := by
  intro B ho hb
  obtain ⟨C,hC,hy,hr⟩ := h₃ _ ho hb
  obtain ⟨D,hD,hx,ht⟩ := h₂ _ hC hy
  obtain ⟨A,hA,hp,hl⟩ := h₁ _ hD hx
  refine ⟨A,hA,hp,?_⟩
  have he (v : H) : J.act (U v) = turn J U (J.act v) := by
    rw [Thermal.Dose.Transport.Physical.turn_apply,J.twice]
  have hm := J.image_mono ((conjugate_mono U hl).trans ht)
  rw [intertwine he,J.image_twice] at hm
  exact hm.trans hr

theorem reframe (he : ∀ v, J.act (U v) = W (J.act v))
    (h₁ : Carries G (conjugate U) p x) (h₂ : Carries G J.image x y)
    (h₃ : Carries G (conjugate W⁻¹) y q) : Carries G J.image p q := by
  intro B ho hb
  obtain ⟨C,hC,hy,hr⟩ := h₃ _ ho hb
  obtain ⟨D,hD,hx,ht⟩ := h₂ _ hC hy
  obtain ⟨A,hA,hp,hl⟩ := h₁ _ hD hx
  refine ⟨A,hA,hp,?_⟩
  have hm := conjugate_mono W⁻¹ ((J.image_mono hl).trans ht)
  rw [intertwine he,conjugate_inv] at hm
  exact hm.trans hr

end Carries

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
