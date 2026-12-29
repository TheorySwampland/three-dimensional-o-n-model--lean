module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass.Visit

/-! Keep the masked update close to its ideal reader for the entire
physical chain. Every intermediate step uses the radius test at that
step alone. The free-box estimate is retained at each endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical MeasureTheory NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d η δ freq z t : ℝ} {g : J → RealTest} {G : ℕ → Prop}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)

/-- This is the actual report on the same spins as the ideal reader.
The origin is omitted at every permitted block update. -/
def masked (P : ℕ → Prop) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (L n : ℕ) :=
  report P (Tagged.Omit.interior (ψ := ψ) (f := f) (R := R) (e := e)
    (freq := freq) (g := g) (m := m) (z := z) (t := t))
    (Tagged.tight h freq hψ) hS (boxUnit hν) L n

omit [MeasurableSpace A] [Fintype J] in
private theorem exact_match {L : ℕ} (P : Recovery.Letter.Sensor A 0 L) (hη : 0 ≤ η) :
    Tag.Match ν η P P := by
  constructor
  · intro i
    simpa only [Recovery.Letter.Sensor.distance,sub_self,abs_zero,Finset.sum_const_zero,
      integral_zero] using hη
  intro V v _ i _
  simpa only [Recovery.Letter.Sensor.distance,sub_self,abs_zero,Finset.sum_const_zero,
    integral_zero] using hη

theorem masked_match {P : ℕ → Prop} {L : ℕ}
    (hp : Tag.Passes ν ψ f R h.continuous e freq g m z t (η/2) δ G)
    (hd : ∀ {M : ℕ} (X : Recovery.Letter.Sensor (A × Tag.Bits) 0 M) i σ,
      ((Tree.one X m (Mask.update ψ f R e freq g m z t)).output.distance
        (Tree.one X m (Tag.update ψ f R e freq g m z t)).output i σ) ≤ η/2)
    (hη : 0 ≤ η) (hδ : η ≤ δ) (hg : ∀ n, P n → G (radius m L n)) (n : ℕ) :
    let W := masked hν hS h hψ P freq g m z t L n
    Tag.Aligned (radius m L n) W.read ∧
      Tag.Match ν η W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) := by
  have hi (s : ℕ) := Tag.ideal_calibrated ν ψ f R h.continuous e freq s
  induction n with
  | zero =>
    simp only [masked,report,Tagged.original hν hS h hψ freq,radius]
    exact ⟨(hi L).aligned,exact_match _ hη⟩
  | succ n ih =>
    let W := masked hν hS h hψ P freq g m z t L n
    by_cases hn : P n
    · have hw := (hi _).marked ih.1 ((ih.2.global 0).trans hδ)
      have hx := Mask.pass h.continuous hp (hd W) (hg n hn) hw
      have ha := Mask.updated ψ f R e freq g m z t (P := W) ih.1 0
      simp only [masked,report,hn,↓reduceIte,Tagged.Omit.rule]
      exact ⟨ha,hx⟩
    simp only [masked,report,hn,↓reduceIte,Tagged.original hν hS h hψ freq]
    exact ⟨(hi _).aligned,exact_match _ hη⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
