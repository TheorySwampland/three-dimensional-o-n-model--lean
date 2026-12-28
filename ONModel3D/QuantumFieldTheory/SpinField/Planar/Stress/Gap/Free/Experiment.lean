module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Infinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Puncture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Result

/-!
# The magnetic pair experiment from local charge readings

The response is linear in the vector before the change of frame.
At each exceptional translation one supplies the original separation
bound together with the weak readings of any leading angular mode.
The resulting chart has no assumption of removability or constancy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Construction Construction.ContactGrid
open Construction.Response (mesh)

open Grading

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action W} {R : Grading.Action V} {B : Form V}
    {d δ : ℝ} {m j : ℕ} {w : W} {v : V}

structure Experiment (A : Grading.Action W) (R : Grading.Action V) (B : Form V)
    (w : W) (d δ : ℝ) where
  S : Finset Space
  origin : 0 ∉ S
  F : Space → W →ₗ[ℝ] ℝ
  smooth : ∀ t ∉ S, ContDiffAt ℝ 2 (fun u => F u w) t
  ward : Ward A S F
  local_test : ∀ a ∈ S, Puncture A R B w d δ (fun u => F u w) a
  q : ℝ
  remote : Remote δ (fun t => F t w) q

def Experiment.chart (e : Experiment A R B w d δ)
    (hf : Floor R) (hb : R.Radial B) (h : R.Law) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (he : Endpoint m d) (hs : A.Spin m w) (hl : A.laplace w = 0) :
    Chart A w :=
  ⟨e.S,e.origin,e.F,fun t ht => (e.smooth t ht).continuousAt,e.ward,
    fun a ha => (e.local_test a ha).small hf hb h hδ hδ' he hs hl e.ward e.smooth,
    e.remote.exterior,e.q,e.remote.sequence⟩

theorem Experiment.constant (e : Experiment A R B w d δ)
    (hf : Floor R) (hb : R.Radial B) (h : R.Law) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (he : Endpoint m d) (hs : A.Spin m w) (hl : A.laplace w = 0) :
    e.F 0 w = e.q :=
  (e.chart hf hb h hδ hδ' he hs hl).constant hl

/-- One experiment for each separated magnetic test, with its own
space containing the coefficients of the shrinking shell readings. -/
def Observed (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    {n : ℕ → ℕ} (U U' : PointSource n) (x : ℕ → Site) (y : Point 2) (c : ℝ)
    (A : Grading.Action W) (w : W) (d δ : ℝ) : Prop :=
  ∀ (k : ℕ) (l : Fin k → Fin 2) (ζ : Config 2 k), Function.Injective ζ →
    (∀ i, ζ i ≠ 0) → (∀ i, ζ i ≠ y) → ∀ ξ : ℕ → Fin k → Site,
    Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 ζ) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
        (R : Grading.Action V) (B : Form V) (e : Experiment A R B w d δ),
        Floor R ∧ R.Radial B ∧ R.Law ∧ Tendsto (fun j =>
          (∫ σ, U.X j σ * U'.X j (QFTInfra.Lattice.MaximalCorrelation.translate (x j) σ) *
            spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure) -
          c * ∫ σ, spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure) atTop (𝓝 (e.F 0 w - e.q))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {U U' : PointSource n} {x : ℕ → Site} {y : Point 2} {c : ℝ}

theorem Observed.pair (ho : Observed ν z U U' x y c A w d δ) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (he : Endpoint m d) (hs : A.Spin m w) (hl : A.laplace w = 0) :
    Pair ν z U U' x y c A w := by
  intro k l ζ hζ h₀ hy ξ hξ
  obtain ⟨V,_,_,R,B,e,hf,hb,h,ht⟩ := ho k l ζ hζ h₀ hy ξ hξ
  exact ⟨e.chart hf hb h hδ hδ' he hs hl,ht⟩

theorem Observed.factor (ho : Observed ν z U U' x y c A w d δ) (hδ : 1/2 < δ) (hδ' : δ < 1)
    {b : Form W} (hb : A.Radial b) (h : A.Law) (he : Endpoint m d) (hp : A.Primary d w)
    (hs : A.Spin m w) :
    PairFactor ν z U U' x y c :=
  pair_factor (he.free hb h hp hs) (ho.pair hδ hδ' he hs (he.free hb h hp hs))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
