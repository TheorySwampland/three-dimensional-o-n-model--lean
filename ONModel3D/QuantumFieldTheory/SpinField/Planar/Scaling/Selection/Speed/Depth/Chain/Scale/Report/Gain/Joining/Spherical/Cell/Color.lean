module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Sector

/-! Signed internal permutations force the two colors to be orthogonal, centered, and of equal norm. The same identities hold after radial projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Symmetry (action vacuum_fixed)
open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Low (layer)
open scoped Classical

variable {G : Reference.Source} {X Y : Sphere.Row}
    {s : Data Q K Δ} {ho : Interaction.OrthogonalLaw Q} {v w : Fin 2 → Hall K Δ} {p : ℝ}

def Color (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q) (v : Fin 2 → Hall K Δ) : Prop :=
  ∀ (g : Internal) (j : Fin 2), action s ho (1,g) (v j) = g.sign j • v (g.perm j)

namespace Color

def flip (i : Fin 2) : Internal := ⟨1,fun j => decide (j = i)⟩

theorem neg (h : Color s ho v) (i : Fin 2) :
    action s ho (1,flip i) (v i) = - v i := by
  rw [h]
  simp [flip,Signed.sign]

theorem same (h : Color s ho v) {i j : Fin 2} (he : j ≠ i) :
    action s ho (1,flip i) (v j) = v j := by
  rw [h]
  simp [flip,Signed.sign,he]

theorem centered (h : Color s ho v) (j : Fin 2) : ⟪v j,vacuum K Δ⟫ = 0 := by
  have he := (action s ho (1,flip j)).inner_map_map (v j) (vacuum K Δ)
  rw [h.neg,vacuum_fixed s ho _,inner_neg_left] at he
  exact neg_eq_self.mp he

theorem perp (h : Color s ho v) (g : Color s ho w) {i j : Fin 2} (he : i ≠ j) :
    ⟪v i,w j⟫ = 0 := by
  have ht := (action s ho (1,flip i)).inner_map_map (v i) (w j)
  rw [h.neg,g.same he.symm,inner_neg_left] at ht
  exact neg_eq_self.mp ht

theorem swap (h : Color s ho v) (i j : Fin 2) :
    action s ho (1,⟨Equiv.swap i j,fun _ => false⟩) (v i) = v j := by
  rw [h]
  simp [Signed.sign]

theorem norm (h : Color s ho v) (i j : Fin 2) : ‖v i‖ = ‖v j‖ := by
  rw [← h.swap i j,LinearIsometryEquiv.norm_map]

theorem diag (h : Color s ho v) (g : Color s ho w) (i j : Fin 2) :
    ⟪v i,w i⟫ = ⟪v j,w j⟫ := by
  rw [← h.swap i j,← g.swap i j,LinearIsometryEquiv.inner_map_map]

theorem cut (h : Color s ho v) (p : ℝ) [FiniteDimensional ℝ (layer K Δ p)] :
    Color s ho (fun j => (layer K Δ p).starProjection (v j)) := by
  intro g j
  rw [Symmetry.action_starProjection,h,map_smul]

end Color

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
