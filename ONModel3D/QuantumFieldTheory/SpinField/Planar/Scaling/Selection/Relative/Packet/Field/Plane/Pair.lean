module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
import Mathlib.Tactic.Linarith

/-! Beyond the sum of the two ball radii the exact word pairing is
bounded by the product of the two centered radial norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Stress MeasureTheory
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Meet.Restart
open Equator.Rigid (normalizedLaw)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}

private theorem integral_pair (u v : Radial.Ambient Q) (H Y : Field 2 → ℝ)
    (hu : u =ᵐ[(normalizedLaw Q).toMeasure] H) (hv : v =ᵐ[(normalizedLaw Q).toMeasure] Y) :
    (∫ ω, H ω * Y ω ∂(normalizedLaw Q).toMeasure) = ⟪u,v⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv] with ω h₁ h₂
  rw [Real.inner_apply,h₁,h₂,mul_comm]

theorem paired (v : Model Q Δ m A) {n k : ℕ} (f : (↥(box n) → A) → ℝ)
    (g : (↥(box k) → A) → ℝ) (i : Site)
    (hi : (Model.ball n).val + (Model.ball k).val < ‖i‖) :
    |⟪(Hilbert.tests v.q).expand (box n) f,
      Layer.translate v.homogeneous i ((Hilbert.tests v.q).expand (box k) g)⟫| ≤
      ‖(v.cylinder f).read v.system‖ * ‖(v.cylinder g).read v.system‖ := by
  have hg : (n:ℝ)+k < ‖i‖ := by
    change 2*((n:ℝ)+1) + 2*((k:ℝ)+1) < ‖i‖ at hi
    linarith only [hi,Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) k]
  have hd : (Model.ball n).val + (Model.ball k).val <
      Critical.Interaction.radius (0-embed i) := by
    rw [zero_sub,Geometry.interaction_radius,Geometry.radius_neg]
    exact hi.trans_le ((embed_norm i).symm.le.trans (Collision.norm_le_radius _))
  obtain ⟨F,hF,hR⟩ := offset v.system (v.cylinder g) (embed i)
  have hp := Radial.disjoint v.system hd ((v.cylinder f).vector v.system) F
  rw [hR,← integral_pair _ _ _ _ ((v.cylinder f).represents v.system) hF] at hp
  rw [word v f g i hg]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
