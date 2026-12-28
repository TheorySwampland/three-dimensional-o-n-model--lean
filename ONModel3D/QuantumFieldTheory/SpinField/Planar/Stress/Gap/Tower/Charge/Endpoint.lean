module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Quotient

/-! # The two remaining tests on actual charge representatives -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier.Ward (Velocity)
open Shell.Visitor (Schedule)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {v : Velocity} {U U' : PointSource n}
    {hn : Tendsto n atTop atTop} {hs : Schedule Δ B z (mesh ∘ n) R C}
    {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {c : Part} {Z : Local c n}

open Gap.Class (Endpoint Angular PrimaryTest)

/-- The tests use the very same mixed kernel, operator and lattice
representatives as the charge construction. Only the harmonic and
conserved endpoints occur. -/
structure EndpointTest (P : System ν z n E) (F : Realization P Δ B) (c : Part) : Prop where
  pair : ∀ (x : P.quotient.space 3) (d : ℝ) (m : ℕ),
    Tier.Aligned F.symmetry.J c (x : P.carrier) →
    F.action.Primary d x → F.action.Spin m x → Endpoint m d → F.action.laplace x = 0 →
    PairFactor ν z (P.quotient.source x) (reflected (P.quotient.source x))
      (fun j => twice ⌊(1/2 : ℝ) * n j⌋₊) (PointSource.image (1/2)) (P.quotient.plane 1 x x)
  angular : ∀ x : P.quotient.space 3, Tier.Aligned F.symmetry.J c (x : P.carrier) →
    F.action.Primary 3 x → F.action.Spin 4 x →
    ∀ U, Class.Spin.Multiplet F.action (Tier.sector F.action (P.quotient.space 3) 4 3) U →
      Class.Spin.test U c = (x : P.carrier) →
      (∀ k, F.action.divergence (fun i => U i k) = 0) →
      Nonempty (Angular ν z Δ B (reflected (P.quotient.source x))
        F.action (P.quotient.plane 1) x.val U)

theorem EndpointTest.primary {F : Realization P Δ B} (htest : EndpointTest P F c) :
    PrimaryTest F.filtration.level c Δ B := by
  let T := F.filtration.level
  refine ⟨?_,htest.pair,?_⟩
  · intro x d m ha hp hs hd
    obtain ⟨R⟩ := F.filtration.residual x d m ha hp hs hd
    exact R.target T.heat.positive x.property hp hs ha
  intro x ha hp hs
  obtain ⟨R⟩ := F.filtration.residual x 3 4 ha hp hs le_rfl
  obtain ⟨D,hD⟩ := R.radial
  obtain ⟨U,hU,he,hdiv⟩ := Class.Spin.tensor (Class.parity (T := T) R)
    T.law hD x.property ha hp hs
  exact .inr ⟨U,hU,he,htest.angular x ha hp hs U hU he hdiv⟩

/-- One extraction works for every positive mirror height. The lattice
insertion is compared with its quotient image by separated readings. -/
theorem extract_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hn : Tendsto n atTop atTop) (hd : Z.Degree 3) (hi : Z.Invisible ν (magneticTests z)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (E : Type)
      (_ : AddCommGroup E) (_ : Module ℝ E) (P : System ν z (n ∘ φ) E)
      (F : Realization P Δ B) (x : P.carrier), x ∈ P.quotient.space 3 ∧
      Class.Image (P.quotient.model 3) F.symmetry.J (Z.along hφ.tendsto_atTop) x ∧
      ∀ u : ℝ, 0 < u → Tendsto (fun j =>
        mixed ν (Z.X (φ j)) (Z.X (φ j)) 0 (twice ⌊u * n (φ j)⌋₊)) atTop
          (𝓝 (P.quotient.plane (2*u) x x)) := by
  obtain ⟨φ,hφ,E,hg,hM,P,⟨F⟩,hx⟩ := extract hν hS h ht hB hl hn
    (fun _ : Unit => Seed.start hd hi)
  obtain ⟨x,hx⟩ := hx ()
  have he : (P.source x).X = (Z.along hφ.tendsto_atTop).X := hx
  refine ⟨φ,hφ,E,hg,hM,P,F,P.project x,?_,F.readings.project_image F.symmetry 3 he,?_⟩
  · exact Readings.project_upper he (hd.along hφ.tendsto_atTop)
  exact fun _ hu => F.readings.project_pair he hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
