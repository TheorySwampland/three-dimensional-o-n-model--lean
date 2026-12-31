module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Meet

/-! Congruence of the measured unions and intersections, including
the two half intervals of a short great-circle arc. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Loop.Time
open Set Filter MeasureTheory Real
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {x : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {t : ℝ × ℝ → ℝ}

theorem Bundle.orbits (h : Bundle G x τ V) (g : Supplied G x) (hc : Dyadic.Choices G x t) :
    Law (Slice.entropy G x t) t ∧ Leg (Slice.entropy G x t) t ∧
      Meet (Slice.entropy G x t) t ∧ LegMeet (Slice.entropy G x t) t := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro θ d d' φ φ' ht hd hd'
    simpa only [combine,ite_true,Aim.pair,Aim.mark_cut,union_self] using
      h.read g hc true ht (Path.cap (φ := φ) (φ' := φ') ht hd hd')
  · intro θ d d' φ ψ φ' ψ' ht hd hd' he hl
    simpa only [combine,ite_true,Aim.mark_pair] using
      h.read g hc true ht (Path.join ht hd hd' he hl)
  · intro θ p φ ht hp
    simpa only [combine,ite_true,Aim.pair,Aim.mark_cut,Bow.join] using
      h.read g hc true ht (Path.leg (φ := φ) hp)
  · intro θ d d' φ ψ φ' ψ' ht hd hd' he hl
    simpa only [combine,Bool.false_eq_true,ite_false,Aim.mark_cut] using
      h.read g hc false ht (Path.join ht hd hd' he hl)
  intro θ p φ ht hp
  simpa only [combine,Bool.false_eq_true,ite_false,Aim.mark_cut] using
    h.read g hc false ht (Path.leg (φ := φ) hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
