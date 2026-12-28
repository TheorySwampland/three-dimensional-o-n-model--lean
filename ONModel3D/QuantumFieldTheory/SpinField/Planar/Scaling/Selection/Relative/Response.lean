module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Algebra

/-! Analytic generators from stationary readings on the letter process.
The marker perturbation and the stationary direction are obtained by
one application of the block channel and by differentiation of the
original pattern functions. Only the test residuals have to converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries complexSeries_constant
  scalar Dependent)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)

variable {A ι α : Type} [Fintype A] [Fintype ι] [DecidableEq ι] {c : ℕ}
    {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}
    {K : Channel c A} {T : Observation ι α}

def Responds (K : Channel c A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (T : Observation ι α) : Prop :=
  ∀ N : ℕ, ∃ M ≥ N, let R := QuotientRing ι F M
    ∃ q : α → R × R, ∀ n ≤ M, ∀ ψ : R →ₐ[ℝ] RealJet n,
      let x := fun i => (ψ (read F M (X i))).val
      let y := readPair ψ ∘ q
      Equation T x y ∧ Stencil.Fits ψ (tangent p F M) (update K _) (generator T y) x

theorem Responds.system (h : Responds K p F T) (hc : Carries K p F)
    (hz : ∀ i, constantCoeff (F i) = 0) : ResponseSystem F T := by
  intro N
  obtain ⟨M,hm,q,hq⟩ := h N
  refine ⟨M,hm,Pattern A,tangent p F M,update K _,q,hc.transport hz M,?_⟩
  intro n hn ψ
  exact ⟨(hq n hn ψ).1,Stencil.projected_of_fits _ _ _ _ _ (hq n hn ψ).2⟩

theorem Responds.probe (h : Responds K p F T) (hc : Carries K p F)
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : Branch.Growth T) : AnalyticProbe (fun i => complexSeries ι (F i)) := by
  have hs := h.system hc hz
  have h0 (i) : constantCoeff (complexSeries ι (F i)) = 0 := by
    rw [complexSeries_constant,hz,Complex.ofReal_zero]
  exact ObservationRing.probe (ObservationRing.centered_growth hg)
    (ObservationRing.centered_marker (hs.along (hs.initial hz hd))) h0 (fun _ => rfl)
    (ObservationRing.centered_jets hs.reading.jets)

theorem Responds.generators (h : Responds K p F T) (hc : Carries K p F)
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : Branch.Growth T) :
    ∃ r : ℕ, ∃ g : Fin r → (ι → ℝ) → ℝ, (∀ i, AnalyticAt ℝ (g i) 0) ∧
      ∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (fun i => complexSeries ι (F i)) z :=
  real_generators_of_probe (h.probe hc hz hd hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
