module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand

/-! The same cutoff works for every extra report that is sensed jointly with the exterior letters, on any allowed enlargement of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : Profile.Panel A} {G : T.Test → X → Direction}
    {x : X} {E : Finset T.I} {n : ℕ} {H M : ℝ}
open Meet.Mixing (mean)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {W : ℤ → Reference.Expansion ℕ A X}
    {q : Letters A} {s : ℕ} {t : ℤ}

def Restored (K : Channel (width m) A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (w : List Signal.Mark)
    (hb : Baseline W s (-(j:ℤ))) (x : X) (k b : ℕ) (B ε M : ℝ) : Prop :=
  ∀ E : Finset (Survey.Index w), ∀ S ⊆ box ⌈exp (b*(j:ℝ))⌉₊,
    ∀ h : Survey.sites K Y w ⊆ S, ∀ {I : Type} [Fintype I] (P : Kernel (↥S → A) I),
    ∀ n ≤ b*j, Survey.Sensed K (j^b) n ((selected h E).join P).prob →
    ∀ (g : I → Direction) (H : ℝ), 0 ≤ H → (∀ i, testNorm k 1 (g i) ≤ H) →
      let T := Survey.panel K Y mark w
      let V := TreeJet.table hb S x
      let G := Profile.test W s (-(j:ℤ)) (S := T.sites)
      testNorm k 1 (V.law (report (channel h) (values T G x E) * report P g) -
        V.law (report (channel h) (clipped T G x E B ε k j) * report P g)) ≤
        H * charge B (-M) j E.card

set_option maxHeartbeats 1200000 in
theorem restored (hb : Baseline W s (-(j:ℤ)))
    (he : ∀ V, Profile.base ∘ Profile.test W s (-(j:ℤ)) (S := V) = mean q V)
    (x : X) (mark : Fin 2 → A → ℝ) (hB : 1 ≤ B) (hε : 0 < ε) (M : ℝ) (b : ℕ)
    (hf : let T := Survey.panel K Y mark w
          ∀ E ⊆ T.legs, ∑ o ∈ T.atoms, mean q T.sites (T.joint o) *
            testNorm k 1 (values T (Profile.test W s (-(j:ℤ))) x E o)^(2+Crop.extra (M+1) ε 2) ≤
              (exp (ε/2*j)*B^E.card)^(2+Crop.extra (M+1) ε 2))
    (hs : ∀ S ⊆ box ⌈exp (b*(j:ℝ))⌉₊, ∀ {I : Type} [Fintype I]
      (F : (↥S → A) → I → ℝ), ∀ n ≤ b*j, Survey.Sensed K (j^b) n F →
        Survey.sparseCost F W s (-(j:ℤ)) x k 2 ≤ exp j) :
    Restored K Y mark w hb x k b B ε M := by
  intro E S hS h I _ P n hn hv g H hH hg
  exact reading h hb he x mark E hB hε M (hf E (subset_univ _)) P
    (hs S hS _ n hn hv) g hH hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
