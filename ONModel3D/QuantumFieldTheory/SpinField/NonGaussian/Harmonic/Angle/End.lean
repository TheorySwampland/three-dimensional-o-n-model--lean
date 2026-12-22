module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Endpoint

/-! Use the preceding even order to identify the endpoint Gram kernel at the arithmetic mean of two rotation angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open Critical.Rotation (continuous_of_gram continuous_mirrorPair
  AngleGram mirrorPair_midpoint continuous_config_angle)

def realKernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) : Critical.Rotation.Kernel 4 :=
  fun _ => eval ν f v

variable [f.NeBot] (h : Limit.Joint ν η f v)

include h in
theorem continuous_chart (a : Fin k → Tag) :
    ContinuousOn (eval ν f v a) (chart k) :=
  Cartesian.continuous h _ _ fun _ hx => chart_injective hx

theorem continuous_vector (i : Fin 3) (a : Fin k → Tag) :
    ContinuousOn (vector h i a) {x | Positive i x} := by
  apply continuous_of_gram
  have ht : MapsTo (fun p : Config 2 k × Config 2 k => mirrorPair i p.1 p.2)
      ({x | Positive i x} ×ˢ {y | Positive i y}) (chart (k+k)) :=
    fun _ hxy => Positive.pair hxy.1 hxy.2
  apply (Complex.continuous_ofReal.comp_continuousOn
    ((continuous_chart h (Fin.append a a)).comp (continuous_mirrorPair i).continuousOn ht)).congr
  exact fun _ hxy => Insertion.inner h a a hxy.1 hxy.2

theorem midpoint (hi : PlaneInvariant (realKernel ν f v) (2*k))
    (hij : i ≠ j) (a : Fin k → Tag) (x : Config 2 k)
    (hp : ∀ s ∈ Ioo (-r) r, Positive i (planeConfigRotation i j hij s x))
    {s t : ℝ} (hs : s ∈ Ioo (-r) r) (ht : t ∈ Ioo (-r) r) :
    let G (b : ℝ) := vector h i a (planeConfigRotation i j hij b x)
    ⟪G s,G t⟫_ℂ = ⟪G ((s+t)/2),G ((s+t)/2)⟫_ℂ := by
  rw [two_mul] at hi
  have hm : (s+t)/2 ∈ Ioo (-r) r := ⟨by linarith [hs.1,ht.1],by linarith [hs.2,ht.2]⟩
  dsimp only
  rw [Insertion.inner h _ _ (hp _ hs) (hp _ ht),Insertion.inner h _ _ (hp _ hm) (hp _ hm)]
  apply congrArg Complex.ofReal
  have he := mirrorPair_midpoint hij x s t
  dsimp only at he
  rw [he]
  exact hi (Fin.append a a) i j hij _ _ ((hp _ hm).pair (hp _ hm))
    (he ▸ (hp _ hs).pair (hp _ ht))

theorem angleGram (hi : PlaneInvariant (realKernel ν f v) (2*k))
    (hij : i ≠ j) (a : Fin k → Tag) (x : Config 2 k)
    (hr : 0 < r) (hp : ∀ t ∈ Ioo (-r) r, Positive i (planeConfigRotation i j hij t x)) :
    AngleGram r (fun t => vector h i a (planeConfigRotation i j hij t x)) := by
  refine ⟨hr,(continuous_vector h i a).comp (continuous_config_angle hij x).continuousOn hp,?_⟩
  intro b hb c hc d hd e he hsum
  rw [midpoint h hi hij a x hp hb hc,midpoint h hi hij a x hp hd he,hsum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
