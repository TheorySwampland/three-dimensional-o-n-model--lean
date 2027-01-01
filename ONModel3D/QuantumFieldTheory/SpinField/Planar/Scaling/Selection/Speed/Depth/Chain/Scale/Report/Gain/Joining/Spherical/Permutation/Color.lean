module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Reading

/-! Compute the two equal norms, mixed entries and projections from the finite sign and swap identities. -/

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
open Permutation (action vacuum_fixed)
open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Low (layer)
open scoped Classical

variable {G : Reference.Source} {X Y : Sphere.Row}
    {s : Data Q K Δ} {ho : SignedLaw Q} {v w : Fin 2 → Hall K Δ} {p : ℝ}

def SignedColor (s : Data Q K Δ) (ho : SignedLaw Q) (v : Fin 2 → Hall K Δ) : Prop :=
  ∀ (g : Internal) (j : Fin 2), action s ho (1,g) (v j) = g.sign j • v (g.perm j)

namespace SignedColor

open Color (flip)

theorem neg (h : SignedColor s ho v) (i : Fin 2) :
    action s ho (1,flip i) (v i) = - v i := by
  rw [h]
  simp [Color.flip,Signed.sign]

theorem same (h : SignedColor s ho v) {i j : Fin 2} (he : j ≠ i) :
    action s ho (1,flip i) (v j) = v j := by
  rw [h]
  simp [Color.flip,Signed.sign,he]

theorem centered (h : SignedColor s ho v) (j : Fin 2) : ⟪v j,vacuum K Δ⟫ = 0 := by
  have he := (action s ho (1,flip j)).inner_map_map (v j) (vacuum K Δ)
  rw [h.neg,vacuum_fixed s ho _,inner_neg_left] at he
  exact neg_eq_self.mp he

theorem perp (h : SignedColor s ho v) (g : SignedColor s ho w) {i j : Fin 2} (he : i ≠ j) :
    ⟪v i,w j⟫ = 0 := by
  have ht := (action s ho (1,flip i)).inner_map_map (v i) (w j)
  rw [h.neg,g.same he.symm,inner_neg_left] at ht
  exact neg_eq_self.mp ht

theorem swap (h : SignedColor s ho v) (i j : Fin 2) :
    action s ho (1,⟨Equiv.swap i j,fun _ => false⟩) (v i) = v j := by
  rw [h]
  simp [Signed.sign]

theorem norm (h : SignedColor s ho v) (i j : Fin 2) : ‖v i‖ = ‖v j‖ := by
  rw [← h.swap i j,LinearIsometryEquiv.norm_map]

theorem diag (h : SignedColor s ho v) (g : SignedColor s ho w) (i j : Fin 2) :
    ⟪v i,w i⟫ = ⟪v j,w j⟫ := by
  rw [← h.swap i j,← g.swap i j,LinearIsometryEquiv.inner_map_map]

theorem cut (h : SignedColor s ho v) (p : ℝ) [FiniteDimensional ℝ (layer K Δ p)] :
    SignedColor s ho (fun j => (layer K Δ p).starProjection (v j)) := by
  intro g j
  rw [Permutation.action_starProjection,h,map_smul]

end SignedColor

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
