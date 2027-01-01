module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Read

/-! Use adjacent table orders on the same analytic representative. -/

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

open Magnetic.Germ (specialize)
open UniqueCFT.Rigidity.Arc (realForm)

theorem restrict_sample {Z : Fin r → MvPowerSeries (Fin r) ℝ}
    (hz : ∀ i, constantCoeff (Z i) = 0) {f : (Fin r → ℝ) → ℝ}
    {v : MvPowerSeries (Fin r) ℝ} {k : ℕ} (hk : k ≤ M)
    (hf : sample Z M f = reduce Z M v) :
    sample Z k f = reduce Z k v := by
  refine Separated.ext fun n hn ψ => Subtype.ext ?_
  obtain ⟨φ,hφ⟩ := Flow.Joint.Arc.reindex hz (hn.trans hk) hn ψ
  change specialize ψ (formal f) = specialize ψ v
  rw [← hφ,← hφ]
  exact congrArg (fun x => (Separated.evaluate (hn.trans hk) φ x).val) hf

theorem lower_agreement {n : ℕ} (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (he : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (h : Agreement a g y ((RealJet.project n).comp ψ)) : Agreement a g y φ := by
  intro t
  specialize h t
  rw [StationaryCoordinates.eval,atRoot_apply] at h ⊢
  apply Subtype.ext
  change specialize φ _ = specialize φ _
  rw [he,he]
  exact congrArg Subtype.val h

variable {a g y}

theorem Agreement.law {k n : ℕ} {ψ : QuotientRing (Fin r) a.drift k →ₐ[ℝ] RealJet n}
    (h : Agreement a g y ψ) (t : Pattern A) :
    (realForm n).val.comp ψ (a.eval k (P t)) = specialize ψ (observed g y t) :=
  congrArg Subtype.val (h t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
