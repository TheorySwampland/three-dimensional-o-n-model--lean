module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Front
import Mathlib.Tactic.Linarith

/-! A mirror at positive distance from the center sends the interior
to the exterior. It is a symmetric isometry on the ordinary space,
so the two radial readings control its pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Equator.Rigid (normalizedLaw)
open Selection.Letter.Packet.Field.Radial
open Selection.Letter.Packet.Field.Annulus (move move_preserving)
open Current.Lattice.Unique
open Matrix
open Stress.Shear.Net (Law.motion Law.motion_preserving Law.pull Law.pull_apply)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) M W)
    (j : Fin 3) (ρ : ℝ)

def plane : Ambient Q →ₗᵢ[ℝ] Ambient Q :=
  (shift s (Pi.single j (2*ρ))).comp (mirrorSpace s.regular hw j)

private theorem twice (y : Point 2) :
    Current.Lattice.Unique.flip j (Current.Lattice.Unique.flip j (y - Pi.single j (2*ρ)) - Pi.single j (2*ρ)) = y := by
  funext i
  by_cases hi : i = j
  · subst i
    simp only [Current.Lattice.Unique.flip,Function.update_self,Pi.sub_apply,Pi.single_eq_same]
    abel
  simp [Current.Lattice.Unique.flip,hi]

private theorem read_test (u : Point 2) (ω : Field 2) (f : SpinTest 2) :
    Law.motion 0 (flipMatrix j) (flipMatrix_orthogonal j) (move u ω) f =
      ω (SchwartzMap.compSubConstCLM ℝ u
        (Law.pull 0 (flipMatrix j)ᵀ (by
          rw [flipMatrix_symm]
          exact flipMatrix_orthogonal j) f)) :=
  rfl

private theorem twice_field (ω : Field 2) :
    let u : Point 2 := Pi.single j (2*ρ)
    let T := Law.motion 0 (flipMatrix j) (flipMatrix_orthogonal j) ∘ move u
    T (T ω) = ω := by
  intro u T
  apply ContinuousLinearMap.ext
  intro f
  change Law.motion 0 (flipMatrix j) (flipMatrix_orthogonal j)
    (move u (Law.motion 0 (flipMatrix j) (flipMatrix_orthogonal j) (move u ω))) f = ω f
  rw [read_test,read_test]
  apply congrArg ω
  apply SchwartzMap.ext
  intro y
  simp only [SchwartzMap.compSubConstCLM_apply,Law.pull_apply,sub_zero,add_zero,flipMatrix_symm,flipMatrix_mulVec]
  exact congrArg f (twice j ρ y)

theorem plane_plane (F : Ambient Q) : plane s hw j ρ (plane s hw j ρ F) = F := by
  let u : Point 2 := Pi.single j (2*ρ)
  have hp := (Law.motion_preserving 0 (flipMatrix j) (flipMatrix_orthogonal j) s.regular hw).comp
    (move_preserving s.normalized u)
  have he (G : Ambient Q) : plane s hw j ρ G = Lp.compMeasurePreserving _ hp G :=
    (Lp.compMeasurePreserving_comp_apply G _ _).symm
  rw [he,he,← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving F (hp.comp hp)).trans
    (.of_forall fun ω => congrArg F (twice_field j ρ ω))

theorem plane_inner (F G : Ambient Q) :
    ⟪F,plane s hw j ρ G⟫ = ⟪G,plane s hw j ρ F⟫ := by
  rw [← (plane s hw j ρ).inner_map_map F (plane s hw j ρ G),plane_plane,real_inner_comm]

variable {ρ : ℝ} {r : Spacing}

private theorem far_side (hr : r.val ≤ ρ) (y : Point 2)
    (hy : Critical.Interaction.radius (Current.Lattice.Unique.flip j (y - Pi.single j (2*ρ)) - 0) < r.val) :
    r.val < Critical.Interaction.radius (y - 0) := by
  have ha := (le_abs_self _).trans (coordinate_le (Current.Lattice.Unique.flip j (y - Pi.single j (2*ρ))) j)
  have hb := (le_abs_self _).trans (coordinate_le y j)
  rw [sub_zero,Stress.Geometry.interaction_radius] at hy ⊢
  have hleft := ha.trans_lt hy
  simp only [Current.Lattice.Unique.flip,Function.update_self,Pi.sub_apply,Pi.single_eq_same] at hleft
  linarith only [hr,hleft,hb]

theorem plane_outside (hr : r.val ≤ ρ) (v : interior Q 0 r) :
    plane s hw j ρ v ∈ exterior s 0 r := by
  have hv := (regionSpace_ball s.regular.products s.regular s.moments 0 r.val).le v.property
  have hm := mirror_region s.regular hw j hv
  have ht := shift_region s (Pi.single j (2*ρ)) hm
  exact regionSpace_le_outer s.regular.products Δ 0 r (fun y hy => far_side j hr y hy) ht

theorem plane_le (hr : r.val ≤ ρ) (v : interior Q 0 r) :
    |⟪(v : Ambient Q),plane s hw j ρ v⟫| ≤ ‖inward s 0 r v‖ ^ 2 := by
  let T : interior Q 0 r → exterior s 0 r := fun x =>
    ⟨plane s hw j ρ x,plane_outside s hw j hr x⟩
  rw [sq]
  exact pairing_le s 0 r T (fun x => ((plane s hw j ρ).norm_map x.val).le)
    (fun x y => plane_inner s hw j ρ x y) v v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
end
