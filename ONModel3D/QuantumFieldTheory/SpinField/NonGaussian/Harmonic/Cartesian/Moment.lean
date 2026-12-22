module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Real
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Basis

/-! The real coordinate moments of both harmonics have the same joint subsequence and allow arbitrary converging representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian

open Filter MeasureTheory QFTInfra.Foundation Spatial
open StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate Topology
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {R : ℕ} {l : ι → Fin 2} {q : ι → Label} {x : ι → Site} {X : ι → Point 2}
    {α : Type*} {f : Filter α} {v : α → ℕ} {η : ℝ}

def lattice (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (q : ι → Label) (l : ι → Fin 2) (x : ι → Site) :=
  ∫ σ, ∏ i, part (l i) (amplitude ν R (q i) (x i) σ) ∂ν.toMeasure

variable [DecidableEq ι]

theorem lattice_eq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (q : ι → Label) (l : ι → Fin 2) (x : ι → Site) :
    lattice ν R q l x =
      ∑ b : ι → Bool, (coeff l b).re * kernel ν R (direct q b) x := by
  simp only [lattice,expand]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => weighted hν _ _ _ _
  intro b _
  have hc := Complex.continuous_re.comp
    ((Word.continuous_read ν R (direct q b) x).const_mul (coeff l b))
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

def limit (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) (q : ι → Label) (l : ι → Fin 2) (X : ι → Point 2) :=
  ∑ b : ι → Bool, (coeff l b).re * Limit.value ν f v (direct q b) X

theorem moving (h : Limit.Joint ν η f v) {β : Type*} {g : Filter β} {u : β → α}
    (hu : Tendsto u g f) (q : ι → Label) (l : ι → Fin 2) (hx : Function.Injective X)
    {z : β → ι → Site} (hz : Lift g (v ∘ u) z X) :
    Tendsto (fun a => lattice ν (2^(v (u a))) q l (z a)) g (𝓝 (limit ν f v q l X)) := by
  simp only [lattice_eq h.free,limit]
  exact tendsto_finsetSum _ fun b _ => (h.moving hu (direct q b) hx hz).const_mul _

theorem continuous [f.NeBot] (h : Limit.Joint ν η f v) (q : ι → Label) (l : ι → Fin 2)
    {S : Set (ι → Point 2)} (hs : ∀ X ∈ S, Function.Injective X) :
    ContinuousOn (limit ν f v q l) S := by
  exact continuousOn_finsetSum _ fun b _ =>
    continuousOn_const.mul (h.continuous (direct q b) hs)

theorem same (h : Limit.Joint ν η f v) {β : Type*} {g : Filter β} [g.NeBot] {u : β → α}
    (hu : Tendsto u g f) (q : ι → Label) (l : ι → Fin 2) (hx : Function.Injective X) :
    limit ν g (v ∘ u) q l X = limit ν f v q l X :=
  Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (h.same hu _ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian
end
