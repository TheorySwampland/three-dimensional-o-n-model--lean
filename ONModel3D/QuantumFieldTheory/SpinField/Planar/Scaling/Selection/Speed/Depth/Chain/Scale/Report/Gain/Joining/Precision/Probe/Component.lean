module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Record

/-! Each exterior color word gives an exact continuous multilinear representative for the whole inner table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
open Network Network.Flow
open Letter.Period.Magnetic.Initial (Layout Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Packet.Sensor (D)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Bump (mesh)
open Visit (radius)
variable {κ : Type} {F : Frame κ} {m M N n : ℕ} (d : ℝ)

open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Window (block compact)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Slot (Mass)
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader)
open Reference (Reader)
open Chart.Child (word Pass display)
open Stress.Multiple.Expansion.Window (Block)
variable {A : Type} [Fintype A]
    {u : ℝ} (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (o : F.Tables)
    {K : Interaction.Kernel 2} {Y : A → Mass F u} {T : Reader A} (ℓ : ℕ)
    (hs : (Slot.scale F ℓ).val/2 < 1/2) (G : Grading F m)
variable (hc : Stress.ConformalLaw μ d)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (ho : Ordinary θ o K d)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (ht : Observes d θ hA hu o μ K Y T) (hm₀ : 0 < m)


include hc hw ho hi ht hm₀

theorem component (f : Window (outside M)) (c : Fin n → Fin 2) :
    moment μ (table d m M T) (part f.val c) ∈ (image ℓ θ hA hs o
  (fun (x : ↥(box M) → Word A m) (i : ↥(box M)) => word ℓ G hu hA θ Y (x i))) := by
  obtain ⟨N,hN,hd,hp,hv,g,hg⟩ := localize d f G hA hm₀ ℓ
  have hv' := hv.trans_lt (by norm_num : (3:ℝ)/8 < 1/2)
  let p : Polynomial (1/4) := ⟨n,c,channel d N f.val,fun j x hx =>
    mem_closedBall_zero_iff.mpr (hg j x hx).2⟩
  have hs' : Separate g p (Visit.radius M N) := fun j x hx => (hg j x hx).1
  let R := reading g.protect g.small hv θ o (p.mass g hw)
  have hr : Visit.Respects θ o hA hv' R :=
    respects g.protect g.small hv hv' θ o _
  have hy := ht _ hv' R (tested g.protect g.small hv θ o _) hr (Letter.Period.Magnetic.Initial.Window.block p) (Letter.Period.Magnetic.Initial.Window.compact p)
    (emits hv hv' θ o g p ho hw hs')
  have hV : box M ⊆ box N := fun _ hx =>
    mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr hN.le))
  let L := Visit.chartLayout ℓ hV hd hp (Visit.border hV)
  refine ⟨display ℓ θ hA hs L R,Visit.keeps θ hA R o hv' hi hr ℓ L hs,fun x => ?_⟩
  have hm' : Measurable (part f.val c) := Finset.measurable_prod _ fun _ _ =>
    (continuous_eval_const _).measurable
  rw [moment_D d hc hm' N m M T x]
  refine (Visit.joint_read hc θ hA hu R o hv' hi hr ℓ hs G hV hd hp (Visit.border hV) hy x).trans ?_
  refine integral_congr_ae (.of_forall fun ω => congrArg (_ * ·) ?_)
  change (∏ i, ω (componentTest (c i) (channel d N f.val (c i)))) = _
  exact prod_congr rfl fun i _ => channel_value d N f.val (c i) ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
