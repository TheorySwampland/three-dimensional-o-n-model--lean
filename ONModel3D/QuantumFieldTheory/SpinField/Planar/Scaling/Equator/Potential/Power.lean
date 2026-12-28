module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Polygon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide

/-! The measured polygon comparison supplies the fixed-angle estimates
for the actual untruncated power law before passing to a common potential. -/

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
  {α : ℝ} {x y : Ω → ℝ} {R : ℝ}
  {A : Shoulder} {Q : Pressure.Family ν S p}

/-- The polygon and the first-angle radial cost supply local boundedness,
diagonal control and integrability at every aperture. The power law
has one arbitrary positive exponent throughout the comparison. -/
theorem ArmLimit.power (h : ArmLimit ν S p L X f)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hl : Window.Pulse.Lattice L X D K H J) (hK : 0 ≤ K) (hH : 0 < H) (hJ : 0 < J)
    (hα : 0 < α)
    (havg : LabelAverage (mixture M (Power.law α) ∘ opening z) (Window.table F z) μ x y R)
    (ha : Window.Pulse.Average L X G μ x y) (hs : Window.Secant F G z c C)
    (hc : 0 < c) (hz : Real.exp z ≤ B)
    (hsector : Sector M U B) (hpoly : Power.Polygon (M ∘ b) b B)
    (hm : Measurable (fun z : (ℝ × ℝ) × ℝ => M z.2 z.1.1 z.1.2))
    (hu : ∀ k, Measurable (Function.uncurry (U (b k))))
    (hest : Radial.Estimate L X g b B) (hv : Variation (M ∘ b) (g ∘ b) W)
    (hw : Work.Directed W) (hadj : Work.Adjacent (M ∘ b) (g ∘ b) W)
    (hfirst : First (g ∘ b))
    (hjoin : ∀ t : ℕ → ℝ, ∀ P ∈ clusterLaws ν S p, ∀ (ht : Tendsto t atTop atTop)
      (hY : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P)),
      ∀ u > 0, ∀ n, ∃ q : Q.Truncation t u n,
        Nonempty (Slide.Join (q.pressure hν hS hp ht hY) A (U ∘ b) W g b t)) :
    Nonempty (Source ν S p (deficit f) (mixture M (Power.law α) ∘ opening z)) := by
  let _ := Power.probability hα
  have hb := hest.aperture
  have ho (k : ℕ) (s : ℝ) : (g ∘ b) 0 s ≤ (g ∘ b) k s :=
    hest.order s (hb.valid k) (hb.valid 0) (hb.order (Nat.zero_le _))
  have hg := (hpoly.linear hb).growth hsector hb (hpoly.geometric hb) hv ho hw.nonneg hfirst
  exact h.slide (A := A) (Q := Q) hν hS hp hl hK hH hJ havg ha hs hc
    (hg.local_bound hα hz havg) hz hsector (hg.inner hα hm) hm hu hest hv hw hadj
    hfirst (hg.diagonal (hb.valid 0)) hjoin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
