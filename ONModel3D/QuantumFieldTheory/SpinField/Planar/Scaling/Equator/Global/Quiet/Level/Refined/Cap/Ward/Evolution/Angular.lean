module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Strip
import Mathlib.Tactic.Linarith

/-! Whenever an angular parametrization agrees with the small rotations
of one positive test, its real-time translates give a holomorphic
vector on a common open rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter MeasureTheory Set
open Scalar (Test)
open Cayley (Far transform joint)
open Real (exp)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ c θ r : ℝ} {d : Scalar.Law Q c Δ} {a : Test Q c}

theorem neighbourhood {p : ℝ → Prop} (h : ∀ᶠ s in 𝓝 0, p s) :
    ∃ ε > 0, ∀ s ∈ Ioo (-ε) ε, p s := by
  obtain ⟨ε,hε,hp⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨ε,hε,fun s hs => hp s ?_⟩
  rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]

open UniqueCFT.Modular
open Planar.Recovery.Plane (space)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {K : StandardSubspace H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem angular (he : AngleReach j K ht) (a : Test Q c) {ψ : ℝ → H}
    (hp : ∀ᶠ θ in 𝓝 (0:ℝ), ∃ h : a.Good θ, ψ θ = j (a.turn ht h).wave) :
    ∃ ε > 0, DifferentiableOn ℂ (fun z : ℂ => unitary K z.re (ψ z.im)) (tube ε) := by
  obtain ⟨r,hr,hw,hn,hq⟩ := Rapidity.two_sides a
  obtain ⟨F,hd,hc,hb,h₀,_⟩ := Rapidity.between he hn hq ⟨add_pos hr hr,hw⟩
  obtain ⟨ε,hε,hi⟩ := neighbourhood
    ((isOpen_Ioo.eventually_mem (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr,hr⟩)).and hp)
  let L (z : ℂ) := z + r*Complex.I
  have hg : DifferentiableOn ℂ (F ∘ L) (tube ε) := by
    refine hd.comp (differentiable_id.add_const _).differentiableOn ?_
    intro z hz
    have hs := (hi _ hz.2).1
    change 0 < (L z).im ∧ (L z).im < r+r
    simp only [L,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
    constructor <;> linarith only [hs.1,hs.2]
  refine ⟨ε,hε,hg.congr ?_⟩
  intro z hz
  obtain ⟨hs,hθ,hy⟩ := hi _ hz.2
  have h₁ : 0 < z.im+r := by linarith only [hs.1]
  have h₂ : z.im+r < r+r := by linarith only [hs.2]
  have hu := Reach.value (U := fun v => (unitary K v).toLinearIsometry)
    hd hc hb h₀ (Rapidity.between he hn hθ ⟨h₁,h₂.trans hw⟩) h₁ h₂.le z.re
  rw [Complex.ofReal_add,add_mul,← add_assoc,Complex.re_add_im] at hu
  rw [hy]
  exact hu.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
