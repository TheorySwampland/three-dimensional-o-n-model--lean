module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Linear

/-! The linear coefficient of a calibrated axis is the same normalized top potential at each fixed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Reference Critical NonGaussian
open Letter.Packet.Field (Model)
open Chain.Scale.Cap.Physical (Stationary)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {ν : Collision.State} {L : LatticeFamily} {p : RealTest}

open Reference.Action Reference.Action.Series Actual MvPowerSeries

variable (z : Stationary v) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    {T : Axis.Kernel v} {H : ℤ → Axis.Potential v} {G : ℤ → Axis.Law v}
    (h : Axis.Solution v T H G) {y : Fin z.rank → ℝ}
    (hy : Axis.Calibrated v z.setup.orthonormalBasis.toBasis z.coordinates.detector G y)

local notation "u" => Axis.coordinates z.setup H

include hν hL hp hQ h hy

set_option maxHeartbeats 900000 in
theorem coordinate (j : ℤ) (i : Fin z.rank) :
    coeff (Finsupp.single () 1) (u j i) = y i := by
  have he (k : ℤ) : coeff (Finsupp.single () 1) (u (k+1) i) =
      coeff (Finsupp.single () 1) (u k i) := by
    rw [Axis.motion z.setup hν hL hp hQ z.outer h,Axis.evolve,Function.comp_apply,
      Letter.step,subst_add (hasSubst_of_constantCoeff_zero (Axis.coordinate_zero z.setup h k)),
      subst_X (hasSubst_of_constantCoeff_zero (Axis.coordinate_zero z.setup h k)),map_add,
      first_subst (Axis.coordinate_zero z.setup h k)]
    simp only [Letter.first_read (z.setup.dynamics.F i),z.setup.dynamics.graph.flat,mul_zero,
      Finset.sum_const_zero,add_zero]
  induction j using Int.induction_on with
  | zero =>
    rw [Axis.position z.setup hν hL hp hQ z.outer h z.coordinates hy,Function.comp_apply,
      first_subst (Axis.line_zero y)]
    have hl (k : Fin z.rank) : coeff (Finsupp.single () 1) (Axis.line y k) = y k :=
      (Axis.line_coeff y k 0).trans (ite_eq_left rfl)
    simp [z.coordinates.tangent,hl]
  | succ n ih => exact (he _).trans ih
  | pred n ih =>
    have hs := he (-(n:ℤ)-1)
    rw [sub_add_cancel] at hs
    exact hs.symm.trans ih

set_option maxHeartbeats 900000 in
theorem ray (j : ℤ) :
    v.U.I v.fixed (term (Finsupp.single () 1) (H j)) = z.setup.potential y := by
  rw [Axis.identify_potential z.setup hν hL hp hQ z.outer h j,Axis.potential,first_pull,
    z.setup.potential_eq]
  simp only [coordinate z hν hL hp hQ h hy,z.setup.dynamics.graph.tangent]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
