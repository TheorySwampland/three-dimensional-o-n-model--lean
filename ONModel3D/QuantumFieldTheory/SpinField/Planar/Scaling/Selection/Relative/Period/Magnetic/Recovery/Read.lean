module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Ascent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Balance

/-! Test the derivative of each stationary pattern against every real
functional on the lower jet. The two local computations share one
cell, so their sums are equal after the zero-sum recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Reference Module MvPowerSeries Network
open Network.Flow (Wide Family)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Magnetic.Germ (sample formal)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Classical

variable {κ A E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℕ} {K : Channel c A} {b : Basis (Fin r) ℝ E}
    {P : Pattern A → MvPowerSeries (Fin r) ℝ} {q : Letters A}
    {G : Fin r → MvPowerSeries (Fin r) ℝ}
    {F : Network.Flow.Frame κ} {o : F.Tables} {η : Wide}
    {X : Family → MvPowerSeries (Fin r) ℝ}
    (a : StationaryCoordinates K b P q G)
    (g : Pattern A → Table.Map F.Tone → ℝ)
    {M n : ℕ} (y : (Fin r → ℝ) → Table.Map F.Tone)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

def observed (g : Pattern A → Table.Map F.Tone → ℝ) (y : (Fin r → ℝ) → Table.Map F.Tone)
    (t : Pattern A) := formal (g t ∘ y)

def Agreement (a : StationaryCoordinates K b P q G)
    (g : Pattern A → Table.Map F.Tone → ℝ) (y : (Fin r → ℝ) → Table.Map F.Tone)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) : Prop :=
  ∀ t, ψ (a.eval M (P t)) = ψ (read a.drift M (observed g y t))

theorem paired {W I : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : Cell W I} {u : ℕ → W} {d : W} (t : Pattern A)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (L : Dual ℝ (Jet ℂ n))
    (h : Fine C u (L (RealJet.dot n (φ (a.eval M (P t))))))
    (k : Response C d (L (RealJet.dot n (φ (read a.drift M (observed g y t)))))) :
    L (RealJet.dot n (φ (a.eval M (P t)))) =
      L (RealJet.dot n (φ (read a.drift M (observed g y t)))) := h.balance k

theorem sampled (h₀ : ∀ t, g t (F.slice o η.width) = frequency q t)
    (hd : ∀ M (y : (Fin r → ℝ) → Table.Map F.Tone), AnalyticAt ℝ y 0 →
      y 0 = F.slice o η.width →
      (∀ t, sample a.drift M (fun z => y z t) = reduce a.drift M (Print.scaled F X η.val t)) →
      ∀ n, n+1 ≤ M → ∀ ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1),
        Agreement a g y ((RealJet.project n).comp ψ) →
        ∀ t (L : Dual ℝ (Jet ℂ n)),
          L (RealJet.dot n (ψ (a.eval M (P t)))) =
            L (RealJet.dot n (ψ (read a.drift M (observed g y t))))) :
    Cylinder.Sampled a o X η g := by
  intro M z hz hz₀ ht t
  symm
  refine ascent (subst a.inverse ∘ P) (observed g z) a.experiment.zero ?_ ?_ t
  · intro i
    rw [observed,Magnetic.Germ.constant,Function.comp_apply,Function.comp_apply,hz₀,h₀]
    exact a.experiment.origin i
  intro n hn φ he i L
  have hh : Agreement a g z ((RealJet.project n).comp φ) := by
    intro p
    rw [StationaryCoordinates.eval,atRoot_apply]
    exact he p
  have hu := hd M z hz hz₀ ht n hn φ hh i L
  rw [StationaryCoordinates.eval,atRoot_apply] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
