module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Gain

/-! At each center it suffices to construct a reflected path,
with no relation between the angular charts of distinct centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Metric Set
open Level.Even.Sign (antipode)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {Q : FieldLaw 2} {c Δ : ℝ} {k : Keeps Q antipode} {d : Law Q c Δ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {U : Motion H} {S : Set H} {q : ℝ}

theorem sector (m : Seamless M) (hΩ : ‖Ω‖ = 1)
    (hu : U Ω = Ω) (hm : ∀ E, conjugate U (M E) = M E)
    (hq : 1 < q) (hq' : q ≤ 2)
    (h : ∀ p : ℂ, ∀ R : ℝ, 0 < R → Nonempty (Path M Ω U S d k p R q)) :
    Gap.Sector M Ω U (generated S) q := by
  refine ⟨?_,hu,hm,hq,hq',?_⟩
  · obtain ⟨v⟩ := h 0 1 one_pos
    refine basic ?_
    rw [← v.base.sector]
    exact ⟨empty Q c,by simp only [empty_wave,v.base.unit]⟩
  intro p R hr
  obtain ⟨v⟩ := h p R hr
  refine ⟨v.samples,v.frame m hΩ hr,?_⟩
  intro Y hy hx hz
  rw [← v.base.sector] at hz
  exact (angles v.base.angular c).preparation (hm _) hu v.contains hy hx hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
