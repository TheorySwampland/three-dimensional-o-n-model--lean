module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Representative

/-! Assemble the moving pressure comparison with one ordered radial
representative at all apertures and the force comparison at three neighboring scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {f : ℕ → FieldLaw 2 → ℝ} {M U : ℝ → ℝ → ℝ → ℝ}
  {W : ℕ → ℝ → ℝ → ℝ} {b : ℕ → ℝ} {B : ℝ}
  {F : ℝ × ℝ → ℝ} {G L g : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {z c C D K H J : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {x y : Ω → ℝ} {R : ℝ}
  {A : Shoulder} {Q : Pressure.Family ν S p}

/-- Use measured force comparisons at the actual angular bands.
The loop identity only needs an error controlled by the angle ratio
and the two work terms. Their vanishing is proved on the column
where the global argument requires it. -/
theorem ArmLimit.slide (h : ArmLimit ν S p L X f)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hl : Window.Pulse.Lattice L X D K H J) (hK : 0 ≤ K) (hH : 0 < H) (hJ : 0 < J)
    (havg : LabelAverage (mixture M ρ ∘ opening z) (Window.table F z) μ x y R)
    (ha : Window.Pulse.Average L X G μ x y) (hs : Window.Secant F G z c C)
    (hc : 0 < c) (hloc : Local (Window.table F z)) (hz : Real.exp z ≤ B)
    (hsector : Sector M U B) (hi : Inner M ρ B)
    (hm : Measurable (fun z : (ℝ × ℝ) × ℝ => M z.2 z.1.1 z.1.2))
    (hu : ∀ k, Measurable (Function.uncurry (U (b k))))
    (hest : Radial.Estimate L X g b B) (hv : Variation (M ∘ b) (g ∘ b) W)
    (hw : Work.Directed W) (hadj : Work.Adjacent (M ∘ b) (g ∘ b) W)
    (hfirst : First (g ∘ b)) (hdiag : ∃ A, ∀ᶠ s in atTop, M (b 0) s s ≤ A)
    (hjoin : ∀ t : ℕ → ℝ, ∀ P ∈ clusterLaws ν S p, ∀ (ht : Tendsto t atTop atTop)
      (hY : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P)),
      ∀ u > 0, ∀ n, ∃ q : Q.Truncation t u n,
        Nonempty (Slide.Join (q.pressure hν hS hp ht hY) A (U ∘ b) W g b t)) :
    Nonempty (Source ν S p (deficit f) (mixture M ρ ∘ opening z)) := by
  obtain ⟨T, _, hlat, hT⟩ := h.budget hν hS hp hl hK hH hJ havg.left havg.support ha hs hc hloc
  refine h.pressure (A := A) (Q := Q) hν hS hp hl hK hH hJ havg ha hs hc hloc hz hsector hi
    hm hu hest hv hw hadj hfirst hdiag ?_
  intro t P hP ht hY hwork u hpos n
  obtain ⟨q, ⟨join⟩⟩ := hjoin t P hP ht hY u hpos n
  have hf := T.orbit_integrable hν hS hp hT hP
  have hr := hest.limit hlat hl hν hS hp hT ht hY
  have hp' := Slide.Profile.of_aperture hest.aperture hest.order hest.radial hf hr
  exact ⟨q, ⟨join.loop hp' hest.aperture.small hpos hwork⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
