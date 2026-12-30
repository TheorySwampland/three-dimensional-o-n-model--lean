module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Reading

/-! The readings below energy three expand strictly. The complementary
subspace without low readings contracts by the high-energy estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed fixed_closed fixedEigen fixedEigen_finite
  average_mem mem_eigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open Chain.Scale.Report.Gain.Carrier.Spin (vacuum_fixed)
open Chain.Scale.Report.Gain.Carrier.Recursion.Hop
open scoped RealInnerProductSpace Classical
open Meet.Green Meet.Resolvent
open Stress.Multiple.Expansion (Index)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)
    {ν : Collision.State} (a : Annulus.Symmetry.Physical.Sample ν (normalizedKernel Q))
    (h : Joint Q) (hΔ : 1/2 < Δ) (hm : 8 ≤ width m)

local notation "X" => fixedEigen v.system v.orthogonal 3
local notation "Z" => vacuum (normalizedKernel Q) Δ
local notation "G" => magneticExtension (normalizedKernel Q)
local notation "D" => bandModes v.system

theorem component (i : Index G Δ 3) :
    evenMode v.system v.orthogonal i ∈ fixedEigen v.system v.orthogonal ((D).degree i) :=
  ⟨mem_eigen.mpr (evenMode_eigen v.system v.orthogonal i),average_mem _ _ _⟩

theorem mode {p : ℝ} (hp : 3 < p) (hlow : low Q Δ p = low Q Δ 3)
    (hs : highRate m p < 1) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∃ M : Mode (hop v a h hΔ hm) (ContinuousLinearMap.id ℝ (sector v)) (project v) ρ C,
        Right M := by
  let _ := complete v
  let ι := {i : Index G Δ 3 // (D).degree i < 3}
  let q : sector v →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun i =>
    (innerSL ℝ (evenMode v.system v.orthogonal i.val)).comp (sector v).subtypeL
  let r (i : ι) := (width m : ℝ) ^ (3 - (D).degree i.val)
  have hq (x : sector v) (i : ι) : q x i = ⟪evenMode v.system v.orthogonal i.val,x.val⟫ := rfl
  have he := evenHop_columns v.system h v.orthogonal a hΔ hp hlow hm
  refine readings (q := q) (a := r) (project_hop v a h hΔ hm) (project_embed v)
    (fun x => ?_) (fun i => ?_) (fun x i => ?_) he.nonneg hs (fun x hx hx' => ?_)
  · funext i
    rw [hq,embed,ContinuousLinearMap.coe_codRestrict_apply,Submodule.subtypeL_apply,
      real_inner_comm]
    exact Low.distinct (v := v) i.property (component v i.val) x.property
  · exact Real.one_lt_rpow (one_lt_two.trans v.wide) (sub_pos.mpr i.property)
  · rw [hq,hop_apply,hq]
    exact evenHop_read v.system h v.orthogonal a hΔ hm i.property.le (component v i.val) x.val
  · change ‖(hop v a h hΔ hm x).val‖ ≤ highRate m p * ‖x.val‖
    rw [hop_apply]
    refine he.contract _ fun i => ?_
    rw [innerSL_apply_apply]
    rcases ((D).range i).2.eq_or_lt with hi | hi
    · have hu := component v i
      rw [hi] at hu
      exact (project_zero v x).mp hx _ hu
    · exact (hq x ⟨i,hi⟩).symm.trans (congrFun hx' ⟨i,hi⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Block
end
