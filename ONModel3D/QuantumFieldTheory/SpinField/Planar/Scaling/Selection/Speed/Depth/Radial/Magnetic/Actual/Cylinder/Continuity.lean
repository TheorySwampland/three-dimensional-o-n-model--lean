module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary

/-! Conditional responses and their centered potential increments
are continuous in every finite panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Update (Layers)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report.Gain.Carrier (energy)
open Meet.Taylor (table kernel)
open UniqueCFT.Report (Law)
open PowerSeries (coeff)

open Chain.Scale.Report.Gain.Carrier.Balance (partialWord table_integral)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open Chain.Scale.Report.Gain.Carrier.Spin (wordMean)
open Update (central posterior potential)
open Update.Field (raw source increment_zero increment_succ)

def LayersLimit (l : Filter I) (H : I → Layers A) (G : Layers A) :=
  ∀ r x, Tendsto (fun i => H i r x) l (𝓝 (G r x))

variable {H : I → Layers A} {G : Layers A}
    (hc : Meet.Mixing.Interior K) (h : Base l p q) (hh : LayersLimit l H G)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
include hh in
theorem energy_limit (r : ℕ) (x : Word A r) :
    Tendsto (fun i => energy (H i) r x) l (𝓝 (energy G r x)) := by
  unfold energy
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => hh _ _

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
include hh in
theorem central_limit (m r : ℕ) (x : Word A (combine r m)) :
    Tendsto (fun i => central m r (H i) x) l (𝓝 (central m r G x)) := by
  unfold central partialWord
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => hh _ _

include hh in
set_option maxHeartbeats 1000000 in
theorem posterior_limit (r k : ℕ) (f : Test A r) (x : Word A r) :
    Tendsto (fun i => posterior hc (h.positive i) r k (H i) f x) l
      (𝓝 (posterior hc h.limit r k G f x)) := by
  simp only [Update.posterior_coeff]
  let F := fun y : Word A (combine r m) =>
    f (Recovery.Layer.Band.Tree.extract (Recovery.Layer.Band.Tree.le_combine r m) y)
  exact coefficient (X := fun _ => F) (X₀ := F)
    (h.posterior_mass (S := box (combine r m)) (kernel (Meet.Terminal.support hc r)) x)
    (energy_limit hh (combine r m)) (fun _ => tendsto_const_nhds) k

include hh in
set_option maxHeartbeats 1000000 in
theorem potential_limit (r k : ℕ) (x : Word A r) :
    Tendsto (fun i => potential hc (h.positive i) r k (H i) x) l
      (𝓝 (potential hc h.limit r k G x)) := by
  simp only [Update.potential_coeff]
  exact (coefficient (h.posterior_mass (S := box (combine r m)) (kernel (Meet.Terminal.support hc r)) x) (energy_limit hh _) (central_limit hh m r) k).const_mul _

include hh in
theorem raw_limit (k : ℕ) :
    LayersLimit l (fun i => raw hc (h.positive i) k (H i)) (raw hc h.limit k G) := by
  intro r x
  cases r with
  | zero => exact potential_limit hc h hh 0 k x
  | succ r =>
    simp only [raw,increment_succ,Pi.sub_apply]
    exact (potential_limit hc h hh (r+1) k x).sub
      (potential_limit hc h hh r k (Meet.Reading.project (Critical.Cut.box_subset (Nat.le_succ r)) x))

include hh h in
theorem center_limit :
    LayersLimit l (fun i => zeroMean (p i) (H i)) (zeroMean q G) := by
  intro r x
  refine (hh r x).sub ?_
  have ht := h.mean (S := box r) (f := fun i => H i r) (g := G r) (hh r)
  simpa only [table_integral,wordMean] using ht

include hh in
theorem source_limit {p' : I → Letters A} {q' : Letters A} (h' : Base l p' q') (k : ℕ) :
    LayersLimit l (fun i => Update.Field.source hc (h.positive i) (p' i) k (H i)) (Update.Field.source hc h.limit q' k G) :=
  center_limit h' (raw_limit hc h hh k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
