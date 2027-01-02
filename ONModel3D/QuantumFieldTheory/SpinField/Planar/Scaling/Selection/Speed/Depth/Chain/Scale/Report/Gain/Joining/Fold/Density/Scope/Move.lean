module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Column

/-! A measured displacement reindexes the background and the solved column together, with the same sampling family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)


variable {g : Filter ℕ} {t : ℕ → ℕ} (he : Tendsto t g l)

include b he in
theorem series :
    Jet.Series (q := fun s => q (t s)) (S := S ∘ t) g (R ∘ t) β hc hκ (fun s => hq (t s)) (fun s => hh (t s))
      D hN (fun s => hs (t s)) u (fun s => w (t s)) r₀ (fun s => Y (t s)) (fun s => F (t s)) := by
  refine ⟨b.rate,fun s => b.built (t s),fun n => ?_⟩
  obtain ⟨j,a,hj,h⟩ := b.stage n
  refine ⟨j,a,hj,fun k hk => ?_⟩
  obtain ⟨d,hd,e,he',h⟩ := h k hk
  refine ⟨d,hd,e,he',fun γ₀ h₀ => ?_⟩
  obtain ⟨γ,hγ,B,hB,C₁,h₁,C₂,h₂,C₃,h₃,h⟩ := h γ₀ h₀
  exact ⟨γ,hγ,B,hB,C₁,h₁,C₂,h₂,C₃,h₃,he.eventually h⟩

include h he in
theorem column :
    Potential.Column (q := fun s => q (t s)) (S := S ∘ t) g (R ∘ t) β hc hκ (fun s => hq (t s)) (fun s => hh (t s))
      D hN (fun s => hs (t s)) ξ (fun s => Y (t s)) (fun s => F (t s))
      (fun s => V (t s)) (fun s => T (t s)) := by
  refine ⟨fun s => h.initial (t s),fun s => h.graded (t s),?_,?_,?_,
    fun n => he.eventually (h.equations n)⟩
  · intro n k hk
    obtain ⟨d,hd,h⟩ := h.forward n k hk
    refine ⟨d,hd,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h⟩ := h γ hγ
    exact ⟨C,hC,he.eventually h⟩
  · intro n
    obtain ⟨j,a,hj,h⟩ := h.backward n
    refine ⟨j,a,hj,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h⟩ := h γ hγ
    exact ⟨C,hC,he.eventually h⟩
  intro n k hk
  obtain ⟨d,hd,c,hc,C,hC,h⟩ := h.error n k hk
  exact ⟨d,hd,c,hc,C,hC,he.eventually h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Scope
end
