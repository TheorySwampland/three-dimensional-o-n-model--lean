module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Trim

/-! The physical cutoffs are nested under the identity on the
underlying grid indices. Positions, evaluated signals, velocities
and all deterministic Taylor coefficients then agree exactly. -/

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

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M L : ℝ} (Δ : ℝ) (a : Spacing) (x : Point 2) (hle : L ≤ M)

theorem trim (hL : 1 ≤ L) (t : Grid.Net.Public H) :
    Root.Trim (table W H k hk M Δ a x t).layout (table W H k hk L Δ a x t).layout
      (Grid.Net.includeIndex k hle) L := by
  refine ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  intro i hi
  have he : i.val ∈ Grid.Net.cells k L := by
    apply (Grid.Net.radial hk hL i.val t.2.1).mpr
    refine le_trans ?_ (show L ≤ 100*L by linarith)
    simpa only [Table.layout,table,Table.scalar,Grid.Net.origin,Grid.Net.relative,
      show Grid.embed 0 = 0 by ext; simp [Grid.embed], smul_zero,Grid.turn_zero,
      sub_zero,Geometry.interaction_radius] using hi
  exact ⟨⟨i.val,he⟩,rfl⟩

theorem retain_signal (t : Grid.Net.Public H) (i : Grid.Net.Index k L) (j : Fin 2) :
    (table W H k hk L Δ a x t).S (i,j) =
      (table W H k hk M Δ a x t).S (Grid.Net.includeIndex k hle i,j) :=
  rfl

theorem retain_velocity (t : Grid.Net.Public H) (i : Grid.Net.Index k L) (b : Axis) (j : Fin 2) :
    (table W H k hk L Δ a x t).V i b j =
      (table W H k hk M Δ a x t).V (Grid.Net.includeIndex k hle i) b j :=
  rfl

theorem retain_weight (ψ : RealTest) (j : Fin 3) (n : ℕ) (t : Grid.Net.Public H)
    (i : Fin n → Grid.Net.Index k L) (b : Fin n → Axis) :
    Taylor.weights (table W H k hk M Δ a x) ψ a.val x j t n (Grid.Net.includeIndex k hle ∘ i) b =
      Taylor.weights (table W H k hk L Δ a x) ψ a.val x j t n i b := by
  fin_cases j <;> rfl

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
