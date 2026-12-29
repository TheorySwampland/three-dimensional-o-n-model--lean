module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical

/-! A common spherical record determines an actual radial state. The
ordinary and the radial norm agree because reflection fixes the record.
No separation of supports is needed to prove preservation of the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom raw placed reflected radial reflected_isometry placed_total)
open Stress.Shear.Net.Law (product_ae)
open Planar.Recovery.Layer.Match.Sphere (Positive conformal_map unit)
open Planar.Recovery.Strong.Magnetic (info)
open FirstZero (RegularLaw)

def block (Q : FieldLaw 2) (a : Block) : Row where
  index := Fin a.n
  color := a.l
  test := a.f
  rule z := ∏ i, gain Q * z i
  continuous := continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_apply _)

theorem block_value (hm : Collision.HasProducts (normalizedLaw Q)) (a : Block) :
    RealizesRow (block Q a) (pull Q (raw hm a)) :=
  pull_ae (product_ae hm a.tests)

theorem placed_value (hm : Collision.HasProducts (normalizedLaw Q)) (a : Atom) (Δ : ℝ) :
    RealizesRow ((block Q a.val).shrink Δ quarter) (pull Q (placed hm Δ 0 quarter a)) :=
  block_value hm (a.val.place Δ quarter 0)

theorem reflected_value (hm : Collision.HasProducts (normalizedLaw Q)) (a : Atom) (Δ : ℝ) :
    RealizesRow (Dual.remote Δ (block Q a.val)) (pull Q (reflected hm Δ 0 quarter a)) :=
  block_value hm ((a.val.invert Δ).place Δ quarter 0)

variable {v : Magnetic Q}

theorem common (hm : Collision.HasProducts (normalizedLaw Q)) (a : Atom)
    (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hi : AEStronglyMeasurable[info interior] v Q.toMeasure)
    (ho : AEStronglyMeasurable[info exterior] v Q.toMeasure) :
    ⟪v,pull Q (placed hm Δ 0 quarter a)⟫_ℝ =
      ⟪v,pull Q (reflected hm Δ 0 quarter a)⟫_ℝ := by
  have hg : (block Q a.val).good := a.property.1
  have hr := placed_value hm a Δ
  have hy : RealizesRow (mirror Δ ((block Q a.val).shrink Δ quarter))
      (pull Q (reflected hm Δ 0 quarter a)) := by
    rw [mirror,Row.shrink_shrink,
      show width four quarter = unit by
        apply Subtype.ext
        norm_num [width,four,quarter,unit],Row.shrink_unit]
    exact reflected_value hm a Δ
  exact (fixed hp hc hi ho (hg.shrink Δ quarter) hr hy).symm

def Represents (Q : FieldLaw 2) (Δ : ℝ) (v : Magnetic Q) (V : space Q Δ)
    (hm : Collision.HasProducts (normalizedLaw Q)) : Prop :=
  ∀ a : Atom, ⟪v,pull Q (reflected hm Δ 0 quarter a)⟫_ℝ =
    ⟪V,radial (normalizedKernel Q) Δ a.val⟫_ℝ

theorem represent (hg : 0 < gain Q) (hreg : RegularLaw (normalizedLaw Q))
    (hm : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q))
    (hc : Stress.ConformalLaw Q Δ) (hp : Positive Q Δ)
    (hK : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ)
    (hi : AEStronglyMeasurable[info interior] v Q.toMeasure)
    (ho : AEStronglyMeasurable[info exterior] v Q.toMeasure) :
    ∃ V : space Q Δ, Represents Q Δ v V hreg.products ∧ ‖V‖ = ‖v‖ := by
  obtain ⟨x,hx,he⟩ := preimage hg hreg hi
  let X : localBall Q := ⟨x,hx⟩
  let a := fun b : Atom => radial (normalizedKernel Q) Δ b.val
  have hP : Stress.ConformalLaw (normalizedLaw Q) Δ := conformal_map hc (gain Q)
  have hs := placed_total hreg hm Δ 0 quarter
  have hI := reflected_isometry hreg.products hP 0 quarter
  have hC := Stress.Shear.Net.Window.cross hreg.products hm hP hK.conformal 0 quarter
  let V := Packet.linear hs a X
  have hh : Represents Q Δ v V hreg.products := by
    intro b
    rw [← he,LinearIsometry.inner_map_map]
    exact Packet.test (V := a) hs hI hC X (fun t => (hC t b).symm)
  refine ⟨V,hh,?_⟩
  have hz : ⟪x,x⟫_ℝ = ⟪V,V⟫_ℝ := by
    refine Packet.test (V := a) hs hI hC X ?_
    intro b
    rw [real_inner_comm,real_inner_comm V]
    have h := (common hreg.products b hp hc hi ho).trans (hh b)
    rwa [← he,LinearIsometry.inner_map_map] at h
  rw [← he,LinearIsometry.norm_map]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hz
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hz.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
