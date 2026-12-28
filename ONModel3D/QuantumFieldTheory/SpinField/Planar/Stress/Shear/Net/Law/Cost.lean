module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Net

/-! Counting the true local table at a fixed grid multiplicity. The
common bound has degree twenty-four in the cutoff and retains the
Taylor power of the physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior
open Fixed StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Scales Reconstructs)
open QFTInfra.WightmanAxiom (JointDistribution)

namespace Sensor

def intensity (k : ℕ) (a : Spacing) := (k:ℝ)^3 * a.val⁻¹^3

def factor (k : ℕ) (c B : ℝ) :=
  (k:ℝ)^3 * (2 * (Grid.Net.capacity k ^ 3 *
    ((6:ℝ)^3 * (cost c B * Grid.Net.capacity k ^ 4))))

theorem intensity_nonneg (k : ℕ) (a : Spacing) : 0 ≤ intensity k a := by
  have : 0 < a.val := a.property
  unfold intensity
  positivity

variable {k : ℕ} {c B M L : ℝ}

theorem factor_pos (hk : 1 ≤ (k:ℝ)) (hc : 0 < c) (hB : 1 ≤ B) :
    0 < factor k c B := by
  have := Grid.Net.capacity_pos k
  have := cost_pos hc hB
  unfold factor
  positivity

theorem layer_cost (hk : 1 ≤ (k:ℝ)) (hc : 0 < c) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (a : Spacing) (j : ℕ) :
    |intensity k a| * (2 * layerCost (Grid.Net.Index k M) c B M (L * (a.val*M)^j)) ≤
      (factor k c B * L) * a.val⁻¹^3 * (a.val*M)^j * M^24 := by
  let n := Grid.dimension (Grid.Net.Index k M)
  have hn : 0 ≤ Grid.dimension (Grid.Net.Index k M) := (Grid.dimension_pos _).le
  have ha : 0 < a.val := a.property
  have hc' := cost_pos hc hB
  have hd := Grid.Net.capacity_pos k
  have he : n ≤ Grid.Net.capacity k * M^3 := Grid.Net.channels hk hM
  rw [abs_of_nonneg (intensity_nonneg k a)]
  calc
    _ ≤ intensity k a * (2 * ((Grid.Net.capacity k * M^3)^3 *
        (6^3 * ((L * (a.val*M)^j * M^3) *
          (cost c B * (Grid.Net.capacity k * M^3)^4))))) := by
      unfold layerCost intensity
      gcongr
    _ = _ := by unfold intensity factor; ring

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
