module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The period tests can use the actual unheated lattice Gram
readings in the cubic subspace. A new refinement is allowed at
each cutoff, while the positive metric is fixed once and for all. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Critical MeasureTheory Thermal Terminal
open Thermal.Crossing (Spectrum)
open NonGaussian (betaChi)
open Uniqueness.Rank.Radial (template)
open Uniqueness.Rank.Radial.Projection (Row combine readingAt grid)
open Reference (Letters Channel)
open QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))
    {A ι X α : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Reference.Detector A X} {P : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}

def Lattice (v : Basis ι ℝ (Radial.Cubic hν hS hp d x))
    (h : Experiment K b D P q) (T : Observation ι α) : Prop :=
  ∀ (a : ℕ → Spacing) (r : ℕ → ι → Row) (w : (↥D.sites → A) → Row),
    let Y := fun s i j => readingAt (grid ν S p (a s)) 0 (r s i) (r s j)
    Vanishing a → Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val) →
    (∀ s i, ∀ z : Radial.Cubic hν hS hp d x,
      ⟪combine (template d x) (r s i),z.val⟫_ℝ = ⟪v i,z⟫_ℝ) →
    h.Tested (fun i => (v i).val) (fun y => combine (template d x) (w y)) →
    (∀ i j, Tendsto (fun s => Y s i j) atTop (𝓝 ⟪v i,v j⟫_ℝ)) →
    ∀ M, ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      Nonempty (Probe q P (force K b D P) T (Y ∘ τ) M)

theorem lattice (hb : Bond.Recovers ν hS p)
    (v : Basis ι ℝ (Radial.Cubic hν hS hp d x))
    (h : Experiment K b D P q) (hn : h.Normalized) {T : Observation ι α}
    (ht : Lattice hν hS hp d x v h T) :
    ∃ G : X →L[ℝ] X →L[ℝ] ℝ, (∀ z : X, z ≠ 0 → 0 < G z z) ∧
      (∀ i j, G (b j) (b i) = ⟪v i,v j⟫_ℝ) ∧
      ∀ M, Nonempty (Test (force K b D P) T h.zero (fun i j => G (b j) (b i)) M) := by
  obtain ⟨a,r,w,G,ha,hl,hr,hw,hG,he,hm,_⟩ :=
    Radial.cubic hν hS hp d x hb Current.bounded_twist v h hn
  refine ⟨G,hG,he,fun M => ?_⟩
  obtain ⟨τ,hτ,⟨u⟩⟩ := ht a r w ha hl hr hw (fun i j => by rw [← he]; exact hm i j) M
  exact u.test h.zero h.flat h.origin (fun i j => by rw [he,he,real_inner_comm])
    (fun i j => (hm i j).comp hτ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
