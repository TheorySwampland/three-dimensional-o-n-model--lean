module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Quadratic

/-! Approximate the inside and the outside of a sphere by finite
scalar rows, keeping the original magnetic probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

variable {R T : Row} {x y : Magnetic Q} {U : Set (Point 2)}

theorem RealizesRow.square (h : RealizesRow R x) : R.square Q :=
  ((Lp.memLp x).ae_eq h).integrable_sq

theorem RealizesRow.inner (h : RealizesRow R x) (g : RealizesRow T y) :
    ⟪x,y⟫_ℝ = Row.pair Q R T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [show ⇑x =ᵐ[Q.toMeasure] R.apply from h,
    show ⇑y =ᵐ[Q.toMeasure] T.apply from g] with ω hx hy
  rw [Real.inner_apply,hx,hy,mul_comm]

theorem RealizesRow.measurable (h : RealizesRow R x) (hu : Supported U R) :
    AEStronglyMeasurable[info U] x Q.toMeasure :=
  hu.measurable.stronglyMeasurable.aestronglyMeasurable.congr
    (show ⇑x =ᵐ[Q.toMeasure] R.apply from h).symm

theorem RealizesRow.sub (h : RealizesRow R x) (g : RealizesRow T y) :
    RealizesRow (R.join T 1 (-1)) (x-y) := by
  unfold RealizesRow at *
  filter_upwards [h,g,Lp.coeFn_sub x y] with ω hx hy hxy
  rw [hxy,Pi.sub_apply,hx,hy,Row.join_apply,one_mul,neg_one_mul,sub_eq_add_neg]

theorem row_vector (h : R.square Q) : ∃ x : Magnetic Q, RealizesRow R x := by
  have hm := (memLp_two_iff_integrable_sq R.continuous_apply.aestronglyMeasurable).mpr h
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem approximate_row (hx : AEStronglyMeasurable[info U] x Q.toMeasure)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : Row, ∃ y : Magnetic Q, Supported U R ∧ RealizesRow R y ∧ dist x y < ε := by
  obtain ⟨F,hF,hd⟩ := approximate hx he
  obtain ⟨R,hR,hr⟩ := cylinder hF
  refine ⟨R,_,hR,?_,hd⟩
  rw [RealizesRow,hr]
  exact BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F

theorem Supported.join (h : Supported U R) (g : Supported U T) (a b : ℝ) :
    Supported U (R.join T a b) :=
  ⟨fun i => by cases i with
    | inl i => exact h.1 i
    | inr i => exact g.1 i,
    fun i => by cases i with
    | inl i => exact h.2 i
    | inr i => exact g.2 i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
