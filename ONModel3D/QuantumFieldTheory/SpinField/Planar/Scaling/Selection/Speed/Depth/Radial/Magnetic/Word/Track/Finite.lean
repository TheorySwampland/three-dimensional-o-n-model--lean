module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Frame

/-! Convert the strip prices into measured comparisons for real and formal rows at the same position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

open Magnetic.Word.Collar (Guard Guards Guarded charge)
open NonGaussian MeasureTheory Real Filter
open Magnetic.Word.Random (Paid)
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A] {q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C c : ℝ} {k B d M : ℕ}
local notation "R" => Meet.Terminal.rule hc

open Magnetic.Word.Collar (radius Bill)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Survey (sparseCost Ancestor)
open PowerSeries
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s d₀ n p : ℕ} {i : ℤ} {x : X}
    {l : Filter ℕ} {j T : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
    {C₀ R₀ S₀ : ℝ}


set_option maxHeartbeats 1100000 in
theorem finite (hc₁ : Latent.Consistent U) (hq : Homogeneous q)
    (hu : ∀ S, Reads (entries q S) U s i) (hp : ∀ S y, 0 < entries q S y)
    (h₁ : Wide U s i d k 4 B R₀) (h₂ : Wide U s i d k ((2*p+1)*2) B S₀)
    (hb : Bill B m d k p M d₀ n C₀ R₀ S₀) (ha : Starts q U i B m s d k n C₀)
    (hd : 1 ≤ d) (hB : 1 ≤ B)
    (hf : ∀ (a : Cell) (h : ℕ), d^3 ≤ h → (a.cost h:ℝ) ≤ exp (B*(d:ℝ)) →
      Funded hc q a h k d d₀) :
    Local K q U k (p+1) M B s d i := by
  intro x hx a h S hr hs I J _ _ F G hfg
  obtain ⟨N,hN,P,hP⟩ := Collar.placed m (show 0+1 ≤ B*d from Nat.mul_pos hB hd)
    hr.2.1 hr.2.2.1
  have hh := hf a h hr.1 hr.2.1
  obtain ⟨W,T',hW,hT⟩ := ha x hx
  obtain ⟨b,β,hβ,v,hv,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hm,hn,hf',hp'⟩ := hb.pay
  have hS := hr.2.2.2.trans (Critical.Cut.box_subset (Collar.inside B m d))
  exact bound hc hs hS P hN F G hq hP hfg (hh.2 hN).2 hc₁ (hu S) (hp S)
    (fun E => h₁ x hx S hr.2.2.2 E) hW hT hv hp' hh.1 hn hf' (Collar.base_pos _) h₃ hβ h₄ h₅
    h₆ h₇ h₈ h₉ (fun E => (h₂ x hx S hr.2.2.2 E).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
