module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar

/-! The same letter chart, strip readings and physical spin
templates determine both the analytic ideal and the metric. Choose
the templates before testing any higher-order Ward residuals.
One potential then suffices for all sufficiently small steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial

open Filter Module Critical MeasureTheory Thermal IsLocalRing Set
open Thermal.Crossing (Spectrum)
open NonGaussian (betaChi)
open Uniqueness.Rank.Radial (template)
open Uniqueness.Rank.Radial.Projection (Row combine readingAt grid)
open Reference QFTInfra.Foundation
open UniqueCFT.Rigidity.Arc (Dependent scalar residual)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))
    {A ι X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Reference.Detector A X} {P : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {T : ℝ → Type} [∀ u, NormedAddCommGroup (T u)] [∀ u, NormedSpace ℝ (T u)]
    [∀ u, CompleteSpace (T u)] {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : ∀ u, T u} {J : B ≃L[ℝ] E} {L : ∀ u, T u → B →L[ℝ] E}
    {Y : ∀ u v, T v → B →L[ℝ] T u} {N : T 1 → B →L[ℝ] B} {e : Basis ι ℝ E}
    {ρ k : ℝ} {R : ∀ u v, T u →L[ℝ] T v}

theorem potential (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (v : Basis ι ℝ (Cubic hν hS hp d x)) (h : Experiment K b D P q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ P i = MvPowerSeries.C (t i) + MvPowerSeries.X i)
    (hρ : 0 < ρ)
    (hL : ∀ u ∈ Ioc (0:ℝ) 1, Chart.Majorant (L u) (o u) ρ k ∧ L u (o u) = J.toContinuousLinearMap)
    (hY : ∀ u ∈ Ioc (0:ℝ) 1, ∀ j ∈ Ioo 0 u,
      Chart.Majorant (Y u j) (o j) ρ (k/(u-j)) ∧ ‖Y u j (o j)‖ ≤ k/(u-j))
    (hN : Chart.Majorant N (o 1) ρ k) (hr : Strip.Restricts o R L Y)
    (hs : Observes K P (force K b D P) (Canonical.observation o J L Y N e)) :
    ∃ (a : ℕ → Spacing) (r : ℕ → ι → Row) (w : (↥D.sites → A) → Row)
      (G : X →L[ℝ] X →L[ℝ] ℝ),
      let H := fun s i j => readingAt (grid ν S p (a s)) 0 (r s i) (r s j)
      Vanishing a ∧ Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val) ∧
      (∀ s i, ∀ z : Cubic hν hS hp d x,
        ⟪combine (template d x) (r s i),z.val⟫_ℝ = ⟪v i,z⟫_ℝ) ∧
      h.Tested (fun i => (v i).val) (fun y => combine (template d x) (w y)) ∧
      (∀ z : X, z ≠ 0 → 0 < G z z) ∧
      (∀ i j, G (b j) (b i) = ⟪v i,v j⟫_ℝ) ∧
      (∀ i j, Tendsto (fun s => H s i j) atTop (𝓝 (G (b j) (b i)))) ∧
      (Detector.Covariant q P (force K b D P) H →
        Balanced K q P (force K b D P) h.zero (fun i j => G (b j) (b i)) ∧
        ∃ m : ℕ, ∃ g : Fin m → (ι → ℝ) → ℝ, (∀ i, AnalyticAt ℝ (g i) 0) ∧
          (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
            Dependent (Experiment.drift K b D P) z) ∧
          ∃ f : X → X, AnalyticAt ℝ f 0 ∧ UniqueCFT.Rigidity.Relative (fun _ => G) f ∧
          (∀ i, Experiment.drift K b D P i - scalar (residual b f i) ∈
            maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun i => scalar (g i))) ∧
          (∃ C > (0:ℝ), ∀ᶠ z in 𝓝 (0:X),
            ‖fun i => g i (b.equivFunL z)‖ ≤ C * ‖f z‖ ∧
            ‖f z‖ ≤ C * ‖fun i => g i (b.equivFunL z)‖) ∧
          ∃ (U : X → ℝ) (α M C δ : ℝ), 0 < α ∧ 0 < M ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
            (∀ᶠ z in 𝓝 (0:X), |U z| ≤ C * ‖f z‖ ^ (1+δ)) ∧
            (∀ᶠ z : X × X in 𝓝 (0,0),
              α * ‖f z.1‖ ^ 2 - M * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1)) := by
  obtain ⟨a,r,w,G,ha,hl,hv,hw,hG,he,hh,haxis⟩ :=
    cubic hν hS hp d x hb ht v h (h.normalized_of_column t hx)
  refine ⟨a,r,w,G,ha,hl,hv,hw,hG,he,hh,fun hc => ?_⟩
  have hg (i j : ι) : G (b j) (b i) = G (b i) (b j) := by
    rw [he,he,real_inner_comm]
  have hpair := haxis (Detector.Covariant.reports h t hx hg hh hc)
  have ho := Canonical.bound o J L Y N e hρ hL hY hN hr
  obtain ⟨m,g,hg',hi,f,hf,hrel,hm,_,hb',hu⟩ := h.potential hs.responds ho hpair hG
  exact ⟨hpair,m,g,hg',hi,f,hf,hrel,hm,hb',hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial
