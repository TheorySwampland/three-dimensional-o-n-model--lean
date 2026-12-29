module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Separated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.SoftPair
import Mathlib.Tactic.Linarith

/-! The actual lattice tail supplies the soft bound on each selected row.
Interior recovery supplies finiteness on the two target rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter MeasureTheory StatisticalMechanics Set Real
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
  (test soft_pair)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer (Test)
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {l : Filter Light.Index} [l.NeBot]

theorem parallel_closure (D W : ℝ) :
    Disjoint (closure (lineBox 0 (-D) W D)) (closure (lineBox 0 2 W D)) := by
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  have hu : closure (lineBox 0 (-D) W D) ⊆ {u : ℂ | u.im ≤ 0} := by
    apply closure_minimal _ (isClosed_le Complex.continuous_im continuous_const)
    intro p hp
    change p.im ≤ 0
    linarith only [(show p.im < -D+D from hp.2.2.2)]
  have hl : closure (lineBox 0 2 W D) ⊆ {u : ℂ | 2 ≤ u.im} :=
    closure_minimal (fun _ hp => hp.2.2.1.le) (isClosed_le continuous_const Complex.continuous_im)
  have hu' : z.im ≤ 0 := hu h₁
  have hl' : 2 ≤ z.im := hl h₂
  linarith only [hu',hl']

theorem reaches_physical (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hl : l ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hr : PlanarRigid Ω M)
    (hPairs : Pairs Ω M t l)
    (hTest : ∀ (D θ : ℝ), 16 ≤ D → θ ∈ Ioc (0:ℝ) (1/8) →
      ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) → ∀ a : Circle,
      ∀ K L : Set ℂ, IsClosed K → IsClosed L →
      K ⊆ lineBox 0 (-D) (D^2) D → L ⊆ lineBox 0 2 (D^2) D →
      (∀ᶠ i in U,
        (∀ j ∈ test t ω (innerUpper D θ) i 0, (exp (t i))⁻¹ • embed j ∈ rotation a ⁻¹' K) ∧
        (∀ j ∈ test t ω (innerLower D θ) i 0, (exp (t i))⁻¹ • embed j ∈ rotation a ⁻¹' L)) →
      Test l ((test t ω (innerUpper D θ)).joint (test t ω (innerLower D θ)))
        (resolvent Ω (M (rotation a ⁻¹' lineBox 0 (-D) (D^2) D))
          (M (rotation a ⁻¹' lineBox 0 2 (D^2) D)))) :
    Reaches (entropy ν) (fun i => exp (t i)) U (probes Ω M) := by
  have hf (D : ℝ) : FiniteInfo Ω (M (lineBox 0 (-D) (D^2) D)) (M (lineBox 0 2 (D^2) D)) :=
    hPairs.finite hl ht hΩ (isOpen_lineBox 0 (-D) (D^2) D)
      ⟨(isOpen_lineBox _ _ _ _).measurableSet,isBounded_lineBox _ _ _ _⟩
      (isOpen_lineBox 0 2 (D^2) D)
      ⟨(isOpen_lineBox _ _ _ _).measurableSet,isBounded_lineBox _ _ _ _⟩
      (parallel_closure D (D^2))
  refine reaches_of_tests hν ht hl hΩ hm hr (fun D _ => hf D) ?_
  intro D θ hD hθ ω hω a K L hK hL hKu hLl hy
  have hd : Disjoint (closure (innerUpper D θ)) (closure (innerLower D θ)) :=
    (parallel_closure D (D^2)).mono ((upper_inside hD hθ).trans subset_closure)
      ((lower_inside hD hθ).trans subset_closure)
  obtain ⟨p,C,hp,hC,hs⟩ := soft_pair ht hω (upper_window D θ) (lower_window D θ) hd
  exact ⟨C,p,hC,hp,hs.filter_mono hl,hTest D θ hD hθ ω hω a K L hK hL hKu hLl hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
