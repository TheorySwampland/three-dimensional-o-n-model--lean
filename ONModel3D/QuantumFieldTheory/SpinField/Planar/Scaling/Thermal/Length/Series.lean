module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Identify
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Series inequality for finite wired XY graphs, `lee/series.md` (1).
First identify the separator in the endpoint-wired graph. Its two edge
restrictions factor exactly. Restoring the deleted couplings separately
in each factor gives the two readings in the original graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series

open StatisticalMechanics PhaseDiagram XY FixedCenter.Four NonGaussian.Bridge
open Ring.Patch (root τ)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

/-- A cut separating the two endpoint patches bounds the wired two-point
function by the product through the cut. No patch needs to be nonempty. -/
theorem split (g : Graph V E) (A B F U : Finset V) (ha : A ⊆ U)
    (_hd : Disjoint U F) (hb : Disjoint B (U ∪ F))
    (h : ∀ e, (g.left e ∈ U → g.right e ∈ U ∪ F) ∧ (g.right e ∈ U → g.left e ∈ U ∪ F)) :
    τ g A B ≤ τ g A F * τ g F B := by
  have hw := Ring.Lattice.Certificate.fourier_identify (Ring.identify g (root A B))
    (wire F) none (some none) 1
  simp only [pow_one] at hw
  calc
    τ g A B ≤ fourier (Ring.identify (Ring.identify g (root A B)) (wire F)).charge
        g.coupling (across V) := hw
    _ = fourier (Ring.identify g (root A F)).charge (inside g U) (pair V) *
        fourier (Ring.identify g (root F B)).charge (outside g U) (pair V) := wired g ha hb h
    _ ≤ τ g A F * τ g F B :=
      mul_le_mul (Word.fourier_mono _ (inside_nonneg g U) (inside_le g U) _)
        (Word.fourier_mono _ (outside_nonneg g U) (outside_le g U) _)
        (fourier_nonneg _ (outside_nonneg g U) _) (Ring.Patch.nonneg g A F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Series
