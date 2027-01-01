module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Plane

/-! Pass a pointwise norm limit of the local catalogue through the physical attachment and dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open Turn
open Draw (Mark output)
open Register (support width_real)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open Raise (shrinkCost Covered Record)
open scoped Classical
variable {B M : Finset Site} {w : Mark D}
open Calibration.Parent (Entries)
open Raise (active idle)
variable {A : Type} [Fintype A] (h : Packet H V) (ht : 1/2+δ+u ≤ 1)
    (hd : Disjoint (Register.support V) B) (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hy : Fits m u r δ Y V) (hb : Covered m Y B)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
open Filter
open scoped Topology
variable {ι : Type} {f : Filter ι}
    {d' : ι → Entries A F (r*(1/2+δ)) r}
    (hd' : Tendsto d' f (𝓝 d))

omit [Fintype A] in
include hd' in
theorem tendsto_active (z : Raise.Touched A h) :
    Tendsto (fun i => Raise.active g η h (d' i) z) f (𝓝 (Raise.active g η h d z)) := by
  have hv : Tendsto (fun j i => d' j (Cluster.site h i) (z i)) f
      (𝓝 (fun i => d (Cluster.site h i) (z i))) :=
    tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd' (Cluster.site h i)) (z i)
  exact (((Raise.occupied g h).product η g.protect (g.room.trans_lt g.small)).cont.tendsto _).comp hv

private theorem product_limit {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {j : ι → N Ω} {x : N Ω} (y : N Λ) (hj : Tendsto j f (𝓝 x)) :
    Tendsto (fun i => N.product (j i) y) f (𝓝 (N.product x y)) :=
  (((N.product (Ω := Ω) (Λ := Λ)).flip y).continuous.tendsto x).comp hj

omit [Fintype A] in
include hd' in
theorem tendsto_attach (z : Record A h B) :
    Tendsto (fun i => Raise.attach g η ht hd
      (N.product (Raise.active g η h (d' i) z.1) (Raise.idle g η hr hp U B z.2))) f
      (𝓝 (Raise.attach g η ht hd
        (N.product (Raise.active g η h d z.1) (Raise.idle g η hr hp U B z.2)))) := by
  have he := tendsto_active g η h d hd' z.1
  exact ((Raise.attach g η ht hd).continuous.tendsto _).comp
    (product_limit (Raise.idle g η hr hp U B z.2) he)

omit [Fintype A] in
include hd' in
theorem tendsto_raw (z : Record A h B) :
    Tendsto (fun i => raw g η h ht hd hr hp hy hb (d' i) U z) f
      (𝓝 (raw g η h ht hd hr hp hy hb d U z)) :=
  ((squeeze g η hy hb).continuous.tendsto _).comp
    (tendsto_attach g η h ht hd hr hp d U hd' z)

omit [Fintype A] in
include hd' in
theorem tendsto_fixed_raw (hY : Register.output m V ⊆ Y) (z : Record A h B) :
    Tendsto (fun i => Raise.raw g η h ht hd hr hp hY hb (d' i) U z) f
      (𝓝 (Raise.raw g η h ht hd hr hp hY hb d U z)) :=
  ((Raise.carry g η h hY hb).continuous.tendsto _).comp
    (tendsto_attach g η h ht hd hr hp d U hd' z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
