module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Empirical

/-! Having the DLR kernels around every site of a square,
os/vector/surface.md, lines 3–10 and 42–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {D Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}
open LayerChain

theorem box_mono : Monotone box := monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ

def Buffered (k : Fin 3) (L w : ℕ) (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ x ∈ face k L, InRegion β (box w) (translate x μ)

theorem Buffered.mono {k : Fin 3} {L l w u : ℕ} (h : Buffered k L w β μ)
    (hl : l ≤ L) (hu : u ≤ w) : Buffered k l u β μ :=
  fun x hx => (h x (face_mono k hl hx)).mono (box_mono hu)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
