module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Letter

/-! Read each original support before forming products. Equality of
the classes is sufficient for every terminal functional on the graph algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Pressure.Convolution (lift)
open Seed.Cap.Occupied

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p D r : ℝ}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000
local notation "E₀" => Spherical.Projection.Carrier.Common E
local notation "V₀" => Body n ha (Spherical.Projection.Carrier.Common E)
local notation "Σ₀" => Convolution.Space M r
def Measures (x : Record n ha (Spherical.Projection.Carrier.Common E))
    (hb : 0 < b) (p D : ℝ) (k : ℕ) (φ : Convolution.Space M r →ₗ[ℝ] ℝ) : Prop :=
  ∀ w, x.read w = (φ (w.map (letter M r E x.width hb p D k)).prod : ℂ)

namespace Measures

variable {x : Record n ha (Spherical.Projection.Carrier.Common E)}
    {hb : 0 < b} {φ : Convolution.Space M r →ₗ[ℝ] ℝ}
    (h : Measures x hb p D k φ)

include h in
theorem product (t : Finset (Finset (Cell n))) (v : V₀) :
    x.read (t.val.map (fun i => Sum.inl ⟨i,embed (E₀) (Record.coordinate i v)⟩)) =
      (φ (∏ i ∈ t, unscale M r x.width b p k i (Record.coordinate i v)) : ℂ) := by
  rw [h _,Multiset.map_map]
  refine congrArg (fun y => (φ y : ℂ)) ?_
  change Multiset.prod _ = Multiset.prod (t.val.map _)
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
  exact congrArg (unscale M r x.width b p k i) (Acceleration.Scalar.real_embed _)

include h in
theorem partition (v : V₀) :
    x.layer.Z v = ∑ t ∈ x.layer.G.families (active n A ha),
      φ (∏ i ∈ t, unscale M r x.width b p k i (Record.coordinate i v)) := by
  rw [x.partition,Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  exact congrArg Complex.re (h.product t v)

include h in
theorem congr {v w : V₀} (he : ∀ i ∈ active n A ha,
    unscale M r x.width b p k i (Record.coordinate i v) =
      unscale M r x.width b p k i (Record.coordinate i w)) :
    x.layer.Z v = x.layer.Z w := by
  rw [h.partition,h.partition]
  refine sum_congr rfl fun t ht => congrArg φ (prod_congr rfl fun i hi => ?_)
  exact he i ((x.layer.G.mem_families.mp ht).1 hi)

end Measures

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
