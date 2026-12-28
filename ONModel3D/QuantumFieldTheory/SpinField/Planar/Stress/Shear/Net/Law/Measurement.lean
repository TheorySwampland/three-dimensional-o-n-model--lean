module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-! One physical root, with its actual intensity. The ordinary
square norm has a polynomial cost at every fixed cutoff and the
three symmetry laws are exact at that same cutoff. -/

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
open Critical.Interaction (OrthogonalLaw Kernel)
open Response (velocity)

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (M Δ : ℝ) (a : Spacing) (x : Point 2) (μ : FieldLaw 2) (ψ : RealTest)

def measurement (j : Fin 3) : Space μ :=
  let D := table W H k hk M Δ a x
  plan μ (Grid.Net.law H).toMeasure D M (intensity k a) (Taylor.weights D ψ a.val x j)

def price (C L : ℝ) (j : Fin 3) : ℝ :=
  factor k (Signal.rate (bound W k μ)) (max 2 (bound W k μ)) * Taylor.coefficient C L j

variable {M Δ μ ψ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)} {C L : ℝ}

theorem price_pos (hs : Taylor.Smooth ψ C L) (μ : FieldLaw 2) (j : Fin 3)
    (hk : 1 ≤ (k:ℝ)) : 0 < price W k μ C L j :=
  mul_pos (factor_pos hk (Signal.rate_pos _) (one_le_two.trans (le_max_left ..)))
    (hs.coefficient_pos j)

theorem initial (hM : 1 ≤ M) (hm : RegularLaw μ) (hw : Reconstructs μ N J)
    (hd : Scales μ Δ) (ho : OrthogonalLaw μ) (hs : Taylor.Smooth ψ C L)
    (f g : RealTest) (j : Fin 3) :
    let Y := measurement W H k hk M Δ a x μ ψ j
    Y ∈ localSpace μ x (203*a.val*M) ∧ Symmetry hm.products x f g j Y ∧
      ‖Y‖ ≤ price W k μ C L j * a.val⁻¹^3 * (a.val*M)^j.val * M^24 := by
  have h := design W H k hk a x hM hm hw hd
  have hp := covariant W H k hk M Δ a x
  obtain ⟨hy,hb⟩ := (hs.valid h a.property j).local_plan hm
    (Grid.Net.law H).toMeasure (intensity k a)
  exact ⟨hy, hs.symmetry h hp hm hw ho a.property f g _ j,
    hb.trans (layer_cost hk (Signal.rate_pos _) (one_le_two.trans (le_max_left ..))
      hM (hs.coefficient_pos j).le a j.val)⟩

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
