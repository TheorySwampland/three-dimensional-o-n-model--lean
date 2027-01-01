module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Read

/-! Compare the sampled letters and the detector on one given finite representative. -/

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
    (g : Pattern A → Table.Map F.Tone → ℝ) (M : ℕ)
    (y : (Fin r → ℝ) → Table.Map F.Tone)

def Rises : Prop :=
  ∀ n, n+1 ≤ M → ∀ ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1),
    Agreement a g y ((RealJet.project n).comp ψ) →
    ∀ t (L : Dual ℝ (Jet ℂ n)),
      L (RealJet.dot n (ψ (a.eval M (P t)))) =
        L (RealJet.dot n (ψ (read a.drift M (observed g y t))))

variable {a g M y}

theorem Rises.pattern (hd : Rises a g M y) (h₀ : ∀ t, g t (y 0) = frequency q t) (t : Pattern A) :
    sample a.drift M (fun z => g t (y z)) = reduce a.drift M (subst a.inverse (P t)) := by
  symm
  refine ascent (subst a.inverse ∘ P) (observed g y) a.experiment.zero ?_ ?_ t
  · intro i
    rw [observed,Magnetic.Germ.constant,Function.comp_apply,Function.comp_apply,h₀]
    exact a.experiment.origin i
  intro n hn φ he i L
  have hh : Agreement a g y ((RealJet.project n).comp φ) := by
    intro p
    rw [StationaryCoordinates.eval,atRoot_apply]
    exact he p
  have hu := hd n hn φ hh i L
  rw [StationaryCoordinates.eval,atRoot_apply] at hu
  exact hu

theorem Rises.coordinate (hd : Rises a g M y) (h₀ : ∀ t, g t (y 0) = frequency q t)
    (hg : ∀ t, AnalyticAt ℝ (g t) (y 0)) (hy : AnalyticAt ℝ y 0) (i : Fin r) :
    sample a.drift M (fun z => Cylinder.coordinate a g (y z) i) =
      reduce a.drift M (MvPowerSeries.X i) :=
  Cylinder.coordinate_sample a g M hg hy (hd.pattern h₀) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
