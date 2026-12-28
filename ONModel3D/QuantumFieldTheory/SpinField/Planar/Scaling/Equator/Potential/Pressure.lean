module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Column

/-! The pressure transfer on the actual trajectory of normalized
magnetization fields at the critical coupling. -/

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

/-- Construct the source used at the global moving apertures from
pressure readings and the signed loop at fixed tests. No limiting
pressure or additive constant is supplied. -/
theorem ArmLimit.pressure (h : ArmLimit ν S p L X f)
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
    (hloop : ∀ t : ℕ → ℝ, ∀ P ∈ clusterLaws ν S p, ∀ (ht : Tendsto t atTop atTop)
      (hY : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P)),
      (∀ a, Tendsto (fun r : ℕ × ℕ => mass a (Work.edge W a (t r.2) r.1)) angles (𝓝 0)) →
      ∀ u > 0, ∀ n, ∃ q : Q.Truncation t u n,
        Nonempty (Pressure.Loop (q.pressure hν hS hp ht hY) A (U ∘ b) b t
          (speed (Orbit.timeAct p) (deficit f) P))) :
    Nonempty (Source ν S p (deficit f) (mixture M ρ ∘ opening z)) := by
  have build := h.observe (A := A) (E := Q.experiment hν hS hp)
    hν hS hp hl hK hH hJ havg ha hs hc hloc hz hsector hi hm hu hest hv hw hadj hfirst hdiag
  refine (build ?_).elim fun T hT => hT.2.2.2.elim fun O =>
    ⟨O.power T hT.2.2.1 hν hS hp hi hz⟩
  intro t P hP ht hY hwork
  have hceil := hloc.of_pulse hs hc hl hK hH hJ havg.support ha
  obtain ⟨T, _, hlat⟩ := h.secant hl hK hH hJ
  have hT := T.budget hν hS hp hlat havg.left havg.support ha hs hceil
  have horder (k : ℕ) (s : ℝ) : (g ∘ b) 0 s ≤ (g ∘ b) k s :=
    hest.order s (hest.aperture.valid k) (hest.aperture.valid 0)
      (hest.aperture.order (Nat.zero_le k))
  obtain ⟨w, hbound⟩ := havg.support.exists
  have hR := (abs_nonneg _).trans hbound.1
  obtain ⟨_, _, hd⟩ := hsector.diagonal hi hest.aperture hz havg hceil hv horder hw.nonneg hdiag
    (hfirst _ (mul_nonneg zero_le_two hR))
  have hb := hv.compact_bound horder hw.nonneg hfirst (hsector.samples hest.aperture) hdiag hd
  exact Q.contact hν hS hp T hT hsector hest.aperture hu hv hd ht hY
    (hest.limit hlat hl hν hS hp hT ht hY) (hw.expense hv horder hfirst hb hadj ht)
    (hloop t P hP ht hY hwork)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
