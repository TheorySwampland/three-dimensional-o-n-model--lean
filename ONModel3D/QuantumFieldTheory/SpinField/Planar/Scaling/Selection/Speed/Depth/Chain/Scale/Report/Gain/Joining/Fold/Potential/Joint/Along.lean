module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Native

/-! Pull back the background, the insertion and the centered estimate along a common moving schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Actual.Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}

theorem along_series (b : Jet.Series g R β hc hκ hq hh D hN hs u w r₀ Y F) (hj : Tendsto j l g) :
    Jet.Series l (R ∘ j) β hc hκ (q := q ∘ j) (S := S ∘ j)
      (fun s => hq (j s)) (fun s => hh (j s)) D hN (fun s => hs (j s)) u
      (fun s => w (j s)) r₀ (fun s => Y (j s)) (fun s => F (j s)) := by
  refine ⟨b.rate,fun s => b.built (j s),fun n => ?_⟩
  obtain ⟨k,t,hk,hw⟩ := b.stage n
  refine ⟨k,t,hk,fun K hK => ?_⟩
  obtain ⟨d,hd,e,he,h⟩ := hw K hK
  refine ⟨d,hd,e,he,fun γ₀ hγ₀ => ?_⟩
  obtain ⟨γ,hγ,B,hB,C₁,h₁,C₂,h₂,C₃,h₃,hr⟩ := h γ₀ hγ₀
  exact ⟨γ,hγ,B,hB,C₁,h₁,C₂,h₂,C₃,h₃,hj.eventually hr⟩

theorem along_column (h : Column g R β hc hκ hq hh D hN hs ξ Y F V T) (hj : Tendsto j l g) :
    Column l (R ∘ j) β hc hκ (q := q ∘ j) (S := S ∘ j)
      (fun s => hq (j s)) (fun s => hh (j s)) D hN (fun s => hs (j s)) ξ
      (fun s => Y (j s)) (fun s => F (j s)) (fun s => V (j s)) (fun s => T (j s)) := by
  refine ⟨fun s => h.initial (j s),fun s => h.graded (j s),?_,?_,?_,
    fun n => hj.eventually (h.equations n)⟩
  · intro n k hk
    obtain ⟨d,hd,hf⟩ := h.forward n k hk
    refine ⟨d,hd,fun γ hγ => ?_⟩
    obtain ⟨C,hC,hw⟩ := hf γ hγ
    exact ⟨C,hC,hj.eventually hw⟩
  · intro n
    obtain ⟨k,t,hk,hf⟩ := h.backward n
    refine ⟨k,t,hk,fun γ hγ => ?_⟩
    obtain ⟨C,hC,hw⟩ := hf γ hγ
    exact ⟨C,hC,hj.eventually hw⟩
  · intro n k hk
    obtain ⟨d,hd,c,hc,C,hC,hw⟩ := h.error n k hk
    exact ⟨d,hd,c,hc,C,hC,hj.eventually hw⟩

omit [Nonempty A] [NormedSpace ℝ X] in
theorem along_native (h : Coordinate.Center.Native g hκ hq R Y F k) (hj : Tendsto j l g) :
    Coordinate.Center.Native l hκ (q := q ∘ j) (S := S ∘ j)
      (fun s => hq (j s)) (R ∘ j) (fun s => Y (j s)) (fun s => F (j s)) k := by
  obtain ⟨r,P,d,L,hr,hP,C,hC,c,hc,hw⟩ := h
  exact ⟨r,P,d,L,hr,hP,C,hC,c,hc,hj.eventually hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
