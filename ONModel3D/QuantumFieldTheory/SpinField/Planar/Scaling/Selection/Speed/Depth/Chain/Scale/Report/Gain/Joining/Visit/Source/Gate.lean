module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The inverse gate at the center has a strict margin, common to all the moving entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template

open Critical Network Filter Flow
open Eliminate (low Label realize)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (p : Template s e u y R A b j c d)

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty B] {m r' : ℕ} {v : Letter.Packet.Field.Model Q Δ m B}
    {s₀ : Setup v r'}
    {a : StationaryCoordinates v.K s₀.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s₀.dynamics.Q) v.q s₀.dynamics.F}
    {α : ℝ} {w : Short.Free.Fields a α}
    {K : Type} [Fintype K] {F : Frame K} {o : F.Tables} {η : Wide}
    (x : Grade.Survey w o η)

set_option maxHeartbeats 1600000

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
private theorem strict_bound {C : (low Q Δ 44) →L[ℝ] (low Q Δ 44)}
    (h : ‖C - 1‖ ≤ 1/4) (i j : κ) :
    |⟪e i,C⁻¹ʳ (e j)⟫_ℝ| < 2 := by
  obtain ⟨hu,hb⟩ := Eliminate.invert (h.trans (by norm_num))
  have h₀ : ‖(1 : (low Q Δ 44) →L[ℝ] (low Q Δ 44))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have h₁ : ‖(1-C)*C⁻¹ʳ‖ ≤ 1/4 * 2 := by
    have h' : ‖1-C‖ ≤ 1/4 := by rwa [norm_sub_rev 1 C]
    exact (norm_mul_le (1-C) C⁻¹ʳ).trans (mul_le_mul h' hb (norm_nonneg C⁻¹ʳ) (by norm_num))
  have h₂ : ‖C⁻¹ʳ‖ ≤ ‖1 + (1-C)*C⁻¹ʳ‖ := by
    rw [sub_mul,one_mul,Ring.mul_inverse_cancel _ hu,add_sub_cancel]
  apply lt_of_le_of_lt (abs_real_inner_le_norm _ _)
  rw [e.orthonormal.1 i,one_mul]
  apply lt_of_le_of_lt (C⁻¹ʳ.le_opNorm _)
  rw [e.orthonormal.1 j,mul_one]
  linarith only [h₂.trans (norm_add_le 1 ((1-C)*C⁻¹ʳ)),h₀,h₁]

theorem gates {M : ℝ} (h : Ready s e c d A M) :
    ∀ᶠ z in 𝓝 0, ∀ i j, |Mark.Book.entry (Grade.dualAt p.frame x.lifted z) i j| ≤ 2 := by
  have he : Grade.matrixAt p.frame x.lifted 0 =
      (Coordinate.read e (adjoint (realize e d Q Δ))).comp
        (Coordinate.synth e (realize e c Q Δ)) :=
    ContinuousLinearMap.ext fun t => DFunLike.congr_fun (x.base.real_gram p.result.valid) t
  have ha := (x.physical.dual (x.unit p.result.valid p.result.control.unit)).2
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h₀ : |Mark.Book.entry (Grade.dualAt p.frame x.lifted 0) i j| < 2 := by
    rw [Grade.dualAt,he,← p.result.control.inverse]
    change |Coordinate.chart e (((adjoint (realize e d Q Δ)).comp
      (realize e c Q Δ))⁻¹ʳ ((Coordinate.chart e).symm (Pi.single j 1))) i| < 2
    rw [Coordinate.component,Coordinate.single]
    exact strict_bound h.gram i j
  filter_upwards [(ha i j).continuousAt.abs.eventually (gt_mem_nhds h₀)] with z hz
  exact le_of_lt hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template
end
