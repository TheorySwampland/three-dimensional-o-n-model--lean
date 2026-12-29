module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Lattice

/-! Fix the cubic basis before choosing any refinement. An ordered pair is
calibrated against half of the ordinary lattice reading, and its two orientations
converge to the same positive form at every order. -/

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

def OrientedLattice (v : Basis ι ℝ (Radial.Cubic hν hS hp d x))
    (h : Experiment K b D P q) (T : Observation ι α) : Prop :=
  ∀ (a : ℕ → Spacing) (r : ℕ → ι → Row) (w : (↥D.sites → A) → Row),
    let Y := fun s i j => readingAt (grid ν S p (a s)) 0 (r s i) (r s j)
    Vanishing a → Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val) →
    (∀ s i, ∀ z : Radial.Cubic hν hS hp d x,
      ⟪combine (template d x) (r s i),z.val⟫_ℝ = ⟪v i,z⟫_ℝ) →
    h.Tested (fun i => (v i).val) (fun y => combine (template d x) (w y)) →
    (∀ i j, Tendsto (fun s => Y s i j) atTop (𝓝 ⟪v i,v j⟫_ℝ)) →
    ∀ M, ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      Nonempty (Reflection.Report q P T (force K b D P) h.zero (Y ∘ τ) M)

theorem oriented_lattice (hb : Bond.Recovers ν hS p)
    (v : Basis ι ℝ (Radial.Cubic hν hS hp d x))
    (h : Experiment K b D P q) (hn : h.Normalized) {T : Observation ι α}
    (ht : OrientedLattice hν hS hp d x v h T) :
    ∃ G : X →L[ℝ] X →L[ℝ] ℝ, (∀ z : X, z ≠ 0 → 0 < G z z) ∧
      (∀ i j, G (b j) (b i) = ⟪v i,v j⟫_ℝ) ∧
      ∀ M, Nonempty (Test (force K b D P) T h.zero (fun i j => G (b j) (b i)) M) := by
  obtain ⟨a,r,w,G,ha,hl,hr,hw,hG,he,hm,_⟩ :=
    Radial.cubic hν hS hp d x hb Current.bounded_twist v h hn
  refine ⟨G,hG,he,fun M => ?_⟩
  obtain ⟨τ,hτ,⟨u⟩⟩ := ht a r w ha hl hr hw (fun i j => by rw [← he]; exact hm i j) M
  exact u.test h.flat h.origin (fun i j => by rw [he,he,real_inner_comm])
    (fun i j => (hm i j).comp hτ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue MvPowerSeries
open Thermal
open UniqueCFT.Rigidity.Arc (Dependent scalar)
open scoped Topology
variable {A ι X α : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Detector A X} {P : Letter.Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {O : Terminal.Observation ι α}
    {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {x : ℕ → E}
    {R : ReferenceData X E V U T}
theorem HasChart.of_axial_readings
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ R.Z 0) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (a : Experiment K b D P q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ P i = C (t i) + MvPowerSeries.X i)
    (ho : Scale.OneLoss O)
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (hb : Bond.Recovers ν hS p) (y : ↥(clusterLaws ν S p))
    (v : Basis ι ℝ (Radial.Cubic hν hS hp d y)) (hna : a.Normalized)
    (hread : Period.OrientedLattice hν hS hp d y v a O)
    (hvis : ∀ r (g : Fin r → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) z) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) y.val →
      R.D (R.Z 0) = 0 ∧ Nonempty (Layer R b (Experiment.drift K b D P)
        (fun z i => g i (b.equivFunL z)) (map σ atTop) x (Speed.cost H β s₀ ℓ)
        (Speed.error β ∘ Speed.time s₀ ℓ) X (Letters A))) :
    HasChart ν S p y.val := by
  obtain ⟨G,hG,_,hu⟩ :=
    Period.oriented_lattice hν hS hp d y hb v a hna hread
  exact HasChart.of_period hν hS hp hs hℓ hβ hH hv hZ hdim a t hx ho hu hG hvis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
