module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Comparison

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Critical Scaling Strong Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open StatisticalMechanics.CenterPlane (observed)
open Cone.Ray (Beyond smooth)
open Light.Plane (family count Discrete rowOn)
open Light.Ultra (operator vector operators sections)
open Light.Edge (genuine)
open Separation.Transfer (Square)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {E : Set ℂ}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {i : Fin 2} {b : Bool} {m : ℕ → ℤ} {D c d : ℝ}
    {ξ η : sections (family ν)} {X : operators Light.Wave.Layer}
    {B : ℕ → Finset UniqueCFT.Entropy.Sweep.Site}

/-- In each time order take the plane limit at fixed positive middle
gap. With both preparations translated far into the matrix half-plane,
the difference then vanishes as the middle gap tends to zero. -/
theorem vanish
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (A : Strip a E) (x : Lp ℝ 2 μ.toMeasure)
    (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hu : (U : Filter ℕ) ≤ atTop)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : ∀ᶠ n in U, rowOn W X n (B n)) (h1 : ∀ p, ‖X.val p‖ ≤ 1)
    (hsep : ∀ᶠ n in U, |(m n:ℝ)| ≤ D * Real.exp (t n) ∧ OnSide i b (m n) (B n) ∧
      Measurable[observed 2 (half (!b) i.succ (m n))] (A.F n))
    (hc : 0 < c) (hd : 0 < d) (hξ : Discrete hν t ξ) (hη : Discrete hν t η) :
    ∃ R : ℝ, ∀ p q, Beyond U t R p → Beyond U t R q →
    let L := operator U (Transfer.whole (A.row hν) (A.row_norm hν))
    let T := operator U (genuine ν W X)
    let x := Cone.Ray.move hν U i b p (smooth hν U (count t c) (vector U ξ))
    let y := Cone.Ray.move hν U i b q (smooth hν U (count t d) (vector U η))
    Tendsto (fun s : ℝ =>
      ⟪x,L (smooth hν U (count t s) (T y))⟫ -
      ⟪x,T (smooth hν U (count t s) (L y))⟫) (𝓝[>] 0) (𝓝 0) := by
  have hm := hsep.mono fun _ hn => hn.1
  have hside := hsep.mono fun _ hn => hn.2
  obtain ⟨f,hf,hshift⟩ := displacement r hν hS ha hl A x hA t ht he U hu
  obtain ⟨C,R,hC,hx⟩ := Word.distant (ht.mono_left hu) i b hm hξ
  obtain ⟨F,L,hF,hy⟩ := Word.distant (ht.mono_left hu) i b hm hη
  refine ⟨max R L,fun p q hp hq => ?_⟩
  exact Word.limit A hu (ht.mono_left hu) he hW hX h1 hside hc hd hC hF
    (hx p (Word.nearer (le_max_left _ _) hp)) (hy q (Word.nearer (le_max_right _ _) hq))
    hf hshift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
