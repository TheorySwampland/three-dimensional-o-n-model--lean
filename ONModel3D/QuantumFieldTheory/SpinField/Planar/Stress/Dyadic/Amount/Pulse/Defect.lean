module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Residual

/-! The error budget of the inner projection is the difference of two centered predictive energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

open Height.Distance

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

def difference {K I L : Type} [Fintype K] [Fintype I] [Fintype L]
    (μ : Grid.Law) (S : Finset Site) (G : K → Observable)
    (X : L → Observable) (U : Matrix L I ℝ) : ℝ :=
  (∑ p, gain μ (read S) G (X p)) - ∑ i, gain μ (read S) G (White.project U X i)

namespace Cell

variable {I : Type} [Fintype I] (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (j : I → Nets.Label) (A B : Finset I)

def both (x : Profile) :=
  pointReading (Sum.elim (site N r ω j A) (site N r ω j B))
    (Sum.elim (amp N ν r ω b j A x) (amp N ν r ω b j B x))

def defect (c : Site) (L : ℕ) (v : Site) (J : Finset Site) (x : Profile) :=
  difference (Block.law (Block.center c L v) (5 * Block.width L)) (Block.region c L J)
    (both N ν r ω b j A B x) (white N ν r ω b j A x) (matrix N r ω j A)
end Cell

def ResidualSplit (ν : Grid.Law) : Prop :=
  ∀ {I : Type} [Fintype I] (N : Nets) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (j : I → Nets.Label) (A : Finset I) (c : Site) (L : ℕ) (v : Site)
    (J : Finset Site) (x : Profile),
    Block.Panel N r ω b j A c L v → J ∈ Block.pinsets v →
    (∀ q, 4 * (N.k : ℝ)^2 ≤ N.length q) →
    (∀ q, N.length q ≤ (3 : ℝ)/10 * Block.width L) →
    (∀ i ∈ A, 0 < N.varying ω b x (j i)) →
    Block.keptInfo N (Grid.Window.standard N.k N.hk) ν r ω b j A c L v J x ≤
      ENNReal.ofReal ((Cell.defect N ν r ω b j (Block.innerRows N ω c L v j A)
        (Block.outerRows N ω c L v j A) c L v J x) / 2) +
      Block.innerInfo N ν r ω b j A c L v J x + Block.outerInfo N ν r ω b j A c L v J x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
