module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sector.Group

/-! Multiplication of charged operators in two separated windows supplies
an eigenvector of the product character. Inversion supplies its inverse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}

namespace Model

variable (a : Model M D Ω J K m j)

open Alphabet (occursOn)

include a

theorem mirror_has {χ : Character (stabilizer M j)} {x : H} (hx : Has χ x) :
    Has (inv χ) (J.act x) := by
  intro u
  rw [← a.mirror,hx,map_smulₛₗ]
  rfl

theorem product {χ ψ : Character (stabilizer M j)} (hχ : occursOn χ) (hψ : occursOn ψ) :
    occursOn (prod χ ψ) := by
  obtain ⟨x,hx,hx'⟩ := hχ
  obtain ⟨y,hy,hy'⟩ := hψ
  obtain ⟨B,ho,hn,hb,hs⟩ := a.independent
  have h1 := a.standard (A := disc 1) Metric.isOpen_ball (Metric.nonempty_ball.mpr one_pos)
    Metric.isBounded_ball
  have h2 := a.standard ho hn hb
  obtain ⟨X,hX,hh,hX'⟩ := sector_nonzero a.abelian a.compact a.fixed h1.2
    (fun u => ((mem_stabilizer.mp u.property).2 _ Metric.isOpen_ball).le) h1.1 hx hx'
  obtain ⟨Y,hY,hk,hY'⟩ := sector_nonzero a.abelian a.compact a.fixed h2.2
    (fun u => ((mem_stabilizer.mp u.property).2 _ ho).le) h2.1 hy hy'
  exact ⟨X (Y Ω),hh.apply (hk.vacuum a.fixed),fun h => (hs X hX Y hY h).elim hX' hY'⟩

theorem alphabet :
    ∃ Γ : Type, ∃ _ : AddCommGroup Γ, Nonempty (Alphabet (stabilizer M j) Γ) := by
  refine Alphabet.of_closed ⟨Ω,?_,?_⟩ ?_ (fun _ _ => a.product)
  · intro u
    change u.val Ω = (1 : ℂ) • Ω
    rw [a.fixed,one_smul]
  · exact norm_ne_zero_iff.mp (by rw [a.ambient.norm]; exact one_ne_zero)
  · rintro χ ⟨x,hx,hx'⟩
    exact ⟨J.act x,a.mirror_has hx,fun h => hx' (J.act.injective (h.trans (map_zero _).symm))⟩

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
