module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Ascent

/-! Every order-zero jet is determined by its residue. The neutral
transfer at this order is the identity, so the real Ward law gives
the base case of the ascent on arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Finset Filter
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Smooth (Available neutral kernel Region separated positions sites)
open scoped Classical Topology ContDiff

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)
    (ha : Available s) (h : Vertex.Joint Q) (I : Fin q → Fin r)

local notation "b" => (width m:ℝ)
local notation "g" => neutralKernel a M p w I

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open UniqueCFT.Rigidity.Ward (drive slot generator logStep primitive Velocity)

attribute [local instance] jetGroup jetSpace jetComplete

variable (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet 0)

theorem zero_rate : rate a M w φ = 0 := by
  have ht := transfer_nilpotent w φ
  rw [pow_one (transfer a M w φ-1),sub_eq_zero] at ht
  simp [rate,generator,logStep,primitive,ht]

private theorem zero_value (x : QuotientRing (Fin r) a.drift M) (c : Jet ℂ 0) :
    c * (φ x).val = residue a.drift M a.experiment.zero x • c := by
  have he : (φ x).val = algebraMap ℝ (Jet ℂ 0) (residue a.drift M a.experiment.zero x) := by
    rw [← Jet.zero_order (φ x).val,Letter.Period.constant_project a.experiment.zero,
      IsScalarTower.algebraMap_apply ℝ ℂ]
    rfl
  rw [he,mul_comm]
  exact (Algebra.smul_def _ _).symm

theorem arc_residue (x : Region q) (c : Fin q → Fin r → Jet ℂ 0) :
    arcKernel a M p w φ q x c =
      ∑ i : Fin q → Fin r, neutralKernel a M p w i x • (∏ j, c j (i j)) := by
  unfold arcKernel
  exact sum_congr rfl fun _ _ => zero_value a M φ _ _

private theorem zero_drive (x : Region q) (Y : Velocity) (c : Fin q → Fin r → Jet ℂ 0) :
    drive Y (rate a M w φ) (arcKernel a M p w φ q) x c =
      -(3*∑ i, Y.scale (positions x i)) • arcKernel a M p w φ q x c := by
  have hs := arc_slots a M p w φ x
  rw [drive,zero_rate]
  simp only [slot,zero_apply,hs.zero,zero_sub,smul_neg,sum_neg_distrib,
    neg_smul,smul_smul,← sum_smul,← sum_mul]
  rw [mul_comm (3:ℝ)]
  rfl

include ha h in
theorem conformal_zero : Conformal p w φ := by
  intro l x hx Y c
  have hs : x ∈ separated (l+2) := region_separated (q := l+2) ▸ hx
  rw [zero_drive]
  simp_rw [arc_residue]
  rw [smul_sum]
  simp_rw [smul_smul]
  exact HasDerivAt.fun_sum fun i _ =>
    (neutral_deriv a M p w ha h i hs Y).smul_const (∏ j, c j (i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
