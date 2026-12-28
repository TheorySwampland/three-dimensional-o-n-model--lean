module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Public

/-! The actual marked net with a uniform phase and common orientation.
Conditioning each counted label on its lattice cell recovers precisely
the rooted average, including the physical normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling
open Mesh.Root (Nets)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin


variable {ν : Grid.Law} {u : Test} {n : ℕ} {A h : ℝ} {N : Nets}

private theorem sfinite_probability {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) : SFinite μ.toMeasure := inferInstance

/-- The sum over all ordinary labels in a given active lattice cell. -/
def cellPair (N : Nets) (b : Bool) (ν : Grid.Law) (W : Grid.Window)
    (n : ℕ) (h M : ℝ) (u : Test) (a : Site) (X : Observable)
    (w : Nets.Sample) : ℝ :=
  ∑ j ∈ N.single w a b, localPair ν W (Grid.heights N.k N.D) N.k n h M u a X
    (N.cellRecord b a (w,j))

theorem Scale.cellPair (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (b : Bool) (hℓ : N.length b = n*h) (W : Grid.Window) (u : Test) (a : Site)
    {X : Observable} (hX : Continuous X) :
    let H := Grid.heights N.k N.D
    let F := Response.Root.cellPair N b ν W n h (Mesh.depth A h) u a X
    Integrable F Nets.law.toMeasure ∧ (∫ w, F w ∂Nets.law.toMeasure) =
      (mesh n).val ^ 3 * (∫ σ, full ν W H N.k n h (Mesh.depth A h) u a
        (moveSpin a σ) * X σ ∂ν.toMeasure) := by
  have : SFinite Nets.law.toMeasure := sfinite_probability Nets.law
  obtain ⟨hi, he⟩ := s.condition hν W (Grid.heights N.k N.D) N.hk u a hX
  obtain ⟨hj, hh⟩ := (N.cellPalm b a).integral hi
  rw [hℓ] at hh
  exact ⟨hj, hh.trans he.symm⟩

def recorded (N : Nets) (b : Bool) (R : Local.Region u) (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (A h : ℝ) (n : ℕ) (x y : Point 2) (w : Nets.Sample) : ℝ :=
  ∑ a ∈ R.roots (mesh n), cellPair N b ν W n h (depth A h) u a
    (Probe.signalProduct z (mesh n) h x y) w

theorem Scale.record (s : Scale n A h) (hν : IsFreeBoundaryState betaChi ν)
    (b : Bool) (hℓ : N.length b = n*h) (R : Local.Region u) (z : Spacing → Spacing)
    (W : Grid.Window) (x y : Point 2) :
    Integrable (recorded N b R ν z W A h n x y) Nets.law.toMeasure ∧
      (∫ w, recorded N b R ν z W A h n x y w ∂Nets.law.toMeasure) =
        paired R ν z W (Grid.heights N.k N.D) N.k A h n x y := by
  let X := Probe.signalProduct z (mesh n) h x y
  have hX : Continuous X := Probe.continuous_signalProduct _ _ _ _ _
  have he (a : Site) := s.cellPair hν b hℓ W u a hX
  have hm : MemLp X 2 ν.toMeasure := hX.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hi (a : Site) : Integrable (fun σ => full ν W (Grid.heights N.k N.D) N.k n h
      (Mesh.depth A h) u a (moveSpin a σ) * X σ) ν.toMeasure :=
    ((s.full_memLp hν W _ N.hk u a).comp_measurePreserving
      ((Threshold.reflected hν).1.stationary a)).integrable_mul hm
  unfold recorded
  refine ⟨integrable_finsetSum _ (fun a _ => (he a).1), ?_⟩
  change _ = ∫ σ, aggregate R ν W (Grid.heights N.k N.D) N.k A h n σ * X σ ∂ν.toMeasure
  simp only [aggregate, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun a _ => (he a).1),
    integral_finsetSum _ (fun a _ => (hi a).const_mul ((mesh n).val ^ 3))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul]
  exact (he a).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
