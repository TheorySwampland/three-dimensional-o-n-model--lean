module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Pose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Result
import Mathlib.Tactic.Linarith

/-! Transport a strict lower reading from the original rows to finite
probes in the two physical rectangles on the same refined mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter MeasureTheory StatisticalMechanics Set Real
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
open NonGaussian (betaChi)
open Plane (entropy)

open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
  {l : Filter Light.Index} [l.NeBot]

theorem reaches_of_tests (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hl : l ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hr : PlanarRigid Ω M)
    (hf : ∀ D : ℝ, 16 ≤ D →
      FiniteInfo Ω (M (lineBox 0 (-D) (D^2) D)) (M (lineBox 0 2 (D^2) D)))
    (hTest : ∀ (D θ : ℝ), 16 ≤ D → θ ∈ Ioc (0:ℝ) (1/8) →
      ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) → ∀ a : Circle,
      ∀ K L : Set ℂ, IsClosed K → IsClosed L →
      K ⊆ lineBox 0 (-D) (D^2) D → L ⊆ lineBox 0 2 (D^2) D →
      (∀ᶠ i in U,
        (∀ j ∈ test t ω (innerUpper D θ) i 0, (exp (t i))⁻¹ • embed j ∈ rotation a ⁻¹' K) ∧
        (∀ j ∈ test t ω (innerLower D θ) i 0, (exp (t i))⁻¹ • embed j ∈ rotation a ⁻¹' L)) →
      let ρ := (test t ω (innerUpper D θ)).joint (test t ω (innerLower D θ))
      ∃ C p : ℝ, 0 ≤ C ∧ 1 < p ∧
        (∀ᶠ j in l, Soft (ρ j) (UniqueCFT.Entropy.Mutual.product (ρ j)) C p) ∧
        Test l ρ (resolvent Ω (M (rotation a ⁻¹' lineBox 0 (-D) (D^2) D))
          (M (rotation a ⁻¹' lineBox 0 2 (D^2) D)))) :
    Reaches (entropy ν) (fun i => exp (t i)) U (probes Ω M) := by
  intro D hD θ hθ y hy
  obtain ⟨ω,hω,hs⟩ := sampled_lower hν t hD hθ hy
  obtain ⟨a,ha⟩ := pose_limit ω U
  have hN : Tendsto (fun i => exp (t i)) U atTop := tendsto_exp_atTop.comp ht
  obtain ⟨K,hK,hKu,hK'⟩ := pose_closed hN hω ha (upper_window D θ)
    (isOpen_lineBox 0 (-D) (D^2) D) (upper_inside hD hθ)
  obtain ⟨L,hL,hLl,hL'⟩ := pose_closed hN hω ha (lower_window D θ)
    (isOpen_lineBox 0 2 (D^2) D) (lower_inside hD hθ)
  obtain ⟨C,p,hC,hp,hSoft,hTests⟩ := hTest D θ hD hθ ω hω a K L hK hL hKu hLl (hK'.and hL')
  let A := lineBox 0 (-D) (D^2) D
  let B := lineBox 0 2 (D^2) D
  obtain ⟨V,hV,he⟩ := hr.rotate a
  have hA := he A (isOpen_lineBox 0 (-D) (D^2) D) (isBounded_lineBox 0 (-D) (D^2) D)
  have hB := he B (isOpen_lineBox 0 2 (D^2) D) (isBounded_lineBox 0 2 (D^2) D)
  have hf' : FiniteInfo Ω (M (rotation a ⁻¹' A)) (M (rotation a ⁻¹' B)) := by
    rw [hA,hB]
    apply Integrable.congr (hf D hD)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hpos
    have h := resolvent_conjugate V hΩ (M A) (M B) (show 0 < r from hpos)
    simpa only [UniqueCFT.Entropy.Kosaki.integrand,hV] using
      (congrArg (fun x : ℝ => x - 1/(1+r)) h).symm
  have hmi : mutualInfo Ω (M (rotation a ⁻¹' A)) (M (rotation a ⁻¹' B)) =
      mutualInfo Ω (M A) (M B) := by
    rw [hA,hB]
    simpa only [hV] using mutualInfo_conjugate V hΩ (M A) (M B)
  have hy' : y+1/2 ≤ mutualInfo Ω (M A) (M B) := by
    by_contra! hy'
    rw [← hmi] at hy'
    have hb := eventually_lt hΩ (Light.Patch.positive _ _) (Light.Patch.normalized _ _)
      hp hC hSoft hTests hf' hy'
    obtain ⟨j,hj,hj'⟩ := ((hs.filter_mono hl).and hb).exists
    exact (not_lt_of_ge hj.le) hj'
  have hv : y + 1/4 < mutualInfo Ω (M A) (M B) := by linarith only [hy']
  exact ⟨y+1/4,probes_of_lt hΩ hm (hf D hD) hv,by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
