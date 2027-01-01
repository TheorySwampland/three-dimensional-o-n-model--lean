module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support

/-! In the real graph algebra the centered term subtracts the same multiple
of the empty graph used by the scalar vacuum. Scalar corrections have no positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Spherical.Projection.Carrier.Common E)) (y : Record n ha (Spherical.Projection.Carrier.Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

open Pressure.Convolution (Carried lift)
open Spherical.Projection.Registration (vacuum)
open Seed.Cap.Occupied

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable (r : ℝ)

local notation "σ" => 1/((n*b:ℕ):ℝ)
local notation "ρ" => 1/(n:ℝ)
local notation "τ" => (ρ)/2

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Spherical.Projection.Carrier.Common E) (Spherical.Projection.Carrier.Common E) k b p c D H)
    (he : x.Even m)

variable (h₀ : total m.empty = M.raw (1/((n*b:ℕ):ℝ)) vacuum) (ht : ∀ i, m.take i = 1)
    (v : Body (n*b) ha (Spherical.Projection.Carrier.Common E))

local notation "ℓ" => letter M r E x.width w.positive p D k
local notation "Y" => (x.axis m he)

include h₀ ht in
theorem point_atom (i : Finset (Cell (n*b))) (z : Spherical.Projection.Carrier.Common E) :
    lift M (step_pos x.width) r (total (Terms.centered m i z)) =
      unscale M r x.width b p k i z -
        algebraMap ℝ (Convolution.Space M r) (scale b p k i.card (m.read i) z) := by
  rw [Terms.centered,scale,scale,_root_.smul_apply,_root_.smul_apply,_root_.sub_apply,
    ContinuousLinearMap.smulRight_apply,ht,one_apply_eq_self,
    Algebra.algebraMap_eq_smul_one]
  simp only [map_smul,map_sub,h₀,Convolution.lift_unit,smul_sub,smul_smul,smul_eq_mul]
  rfl

include h₀ ht in
theorem atom {j : Object (Cell (n*b))} (hj : j ∈ atoms x.layer.G x.layer.S) :
    lift M (step_pos x.width) r (total ((Y).image v j)) =
      Interpret.centered x.layer.G (((x.axis m he).local_fee.field (q.parameters x)).a v) (Interpret.first x.board (ℓ) v) j := by
  cases j with
  | inl i =>
    have hi : i ∈ active (n*b) A ha := inl_mem_disjSum.mp hj
    have hs : ((x.axis m he).local_fee.field (q.parameters x)).a v i = scale b p k i.card (m.read i) (Record.coordinate i v) := by
      exact (congrArg Complex.re ((Y).scalar hi v)).trans (Complex.ofReal_re _)
    change _ = Interpret.first x.board (ℓ) v i -
      algebraMap ℝ (Convolution.Space M r) (((x.axis m he).local_fee.field (q.parameters x)).a v i)
    rw [first M r x w.positive p D k v hi,hs]
    exact point_atom x r m h₀ ht i _
  | inr t =>
    have hs := mem_powerset.mp (mem_filter.mp (inr_mem_disjSum.mp hj)).1
    change lift M (step_pos x.width) r (total
      (Cost.adjustment x.layer.G (fun i => scale b p k i.card (m.read i) ((Y).pick i v)) t •
        m.empty)) = algebraMap ℝ (Convolution.Space M r)
        (Cost.adjustment x.layer.G (((Y).local_fee.field (q.parameters x)).a v) t)
    rw [(Y).adjusted (q.parameters x) hs v,map_smul,h₀,map_smul,Convolution.lift_unit,
      Algebra.algebraMap_eq_smul_one]

include h₀ ht in
theorem atom_support (hv : ∀ i ∈ active (n*b) A ha,
      Carried (M.Valid Cell.center (σ) i) (total (Record.coordinate i v)))
    {j : Object (Cell (n*b))} (hj : j ∈ atoms x.layer.G x.layer.S) :
    Carried (M.Valid Cell.center (σ) (Cost.visible j)) (total ((Y).image v j)) := by
  cases j with
  | inl i =>
    have hi : i ∈ active (n*b) A ha := inl_mem_disjSum.mp hj
    change Carried (M.Valid Cell.center (σ) i)
      (total (Terms.centered m i (Record.coordinate i v)))
    rw [Terms.centered,scale,_root_.smul_apply,_root_.sub_apply,
      ContinuousLinearMap.smulRight_apply,ht,one_apply_eq_self,
      map_smul,map_sub,map_smul,h₀]
    exact ((hv _ hi).sub ((Carried.raw M _ (M.vacuum_valid ..)).smul _)).smul _
  | inr t =>
    change Carried (M.Valid Cell.center (σ) (∅ : Finset (Cell (n*b)))) (total
      (Cost.adjustment x.layer.G (fun i => scale b p k i.card (m.read i) ((Y).pick i v)) t •
        m.empty))
    rw [map_smul,h₀]
    exact (Carried.raw M _ (M.vacuum_valid ..)).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
